#!/usr/bin/env python3
"""Counts how much of ordinary code the prover proves. See README.md beside this file.

  count/count.py                     run all programs and compare with record.txt
  count/count.py --write             and write what is found to record.txt
  count/count.py --part 1/2          every second program (the GitHub checks)
  count/count.py --only REGEX        only the programs whose name it is in; with their errors
  count/count.py --show NAME         print one program
  count/count.py --app FOLDER        the rewrites of an app that is not in this repository
"""

import argparse
import concurrent.futures
import os
import re
import sys
import tempfile

import app
import programs
import rewrites
import select_where

HERE = os.path.dirname(os.path.abspath(__file__))

# What an error says of a program whose claim is true.
NOT_PROVED = ("E0311", "E0312", "E0248", "TIMEOUT")
CALLED_FALSE = ("E0310", "E0300")

# At most so many programs are run a second time, one by one.
AGAIN = 20

PROVED, UNPROVED, FALSE, BROKEN = "proved", "not proved", "called false", "broken"


def written_out(name):
    """The programs of the file `name`, each written out in it."""
    with open(f"{HERE}/{name}") as file:
        parts = re.split(r"^## (\S+)( \(false\))?\n", file.read(), flags=re.M)[1:]
    return [
        programs.Program(name, not false, source.rstrip("\n") + "\n")
        for name, false, source in zip(parts[::3], parts[1::3], parts[2::3])
    ]


def sets():
    """The programs of the repository, each once: what an earlier set has is left out of a later."""
    found = [(key, p) for key, set_ in (
        ("rewrites", rewrites.programs()),
        ("select-where", select_where.programs()),
        ("loops", written_out("loops.txt")),
        ("lambdas", written_out("lambdas.txt")),
    ) for p in set_]
    once = {}
    for key, program in found:
        once.setdefault(program.source, program._replace(name=f"{key}/{program.name}"))
    if len({p.name for p in once.values()}) < len(once):
        raise ValueError("two programs have one name")
    return list(once.values())


def state(errors):
    codes = {e["code"] for e in errors}
    if not codes:
        return PROVED
    if not codes <= {*NOT_PROVED, *CALLED_FALSE}:
        return BROKEN
    return FALSE if codes & {*CALLED_FALSE} else UNPROVED


def read_text(path):
    if not os.path.exists(path):
        return ""
    with open(path) as file:
        return file.read()


def read_record(path):
    """{name: state} of what the record says is not proved."""
    return {name: said for said, name in re.findall(rf"^({UNPROVED}|{FALSE}): (.*)$", read_text(path), re.M)}


def table(true_programs, states):
    """`proved of all` for each set, and together."""
    groups = {}
    for program in true_programs:
        groups.setdefault(program.name.split("/")[0], []).append(states[program.name] == PROVED)
    rows = [(key, sum(oks), len(oks)) for key, oks in groups.items()]
    if len(rows) > 1:
        rows.append(("all together", sum(r[1] for r in rows), sum(r[2] for r in rows)))
    return [f"{key:14}{proved:5} of {total:4}  {round(100 * proved / total)} %" for key, proved, total in rows]


def record_text(all_programs, states):
    """The whole of record.txt. It says all there is to say, so that a program that comes, goes or
    changes its answer changes the file."""
    true_programs = [p for p in all_programs if p.true]
    return (
        "# How much of ordinary code is proved, and what is not. Written by `count/count.py --write`.\n\n"
        + "\n".join(table(true_programs, states)) + "\n"
        + f"false ones, all refused: {len(all_programs) - len(true_programs)}\n\n"
        + "".join(f"{states[p.name]}: {p.name}\n" for p in true_programs if states[p.name] != PROVED)
    )


def run_all(chosen, arguments, work, record):
    """{name: (state, errors, seconds)}. What is not as the record says is run once more with
    nothing beside it, as the prover stops a question that takes too long on a busy machine; but
    not when it is so many that something has really changed."""
    def one(program):
        folder = os.path.join(work, re.sub(r"\W+", "-", program.name))
        if isinstance(program, app.Rewrite):
            program.write(folder)
        else:
            programs.write(folder, program.source)
        errors, seconds = programs.check(arguments.entia, folder, arguments.seconds)
        return state(errors), errors, seconds

    with concurrent.futures.ThreadPoolExecutor(arguments.jobs) as pool:
        found = dict(zip([p.name for p in chosen], pool.map(one, chosen)))
    other = [p for p in chosen if p.true and found[p.name][0] != record.get(p.name, PROVED)]
    if len(other) <= AGAIN:
        found.update({program.name: one(program) for program in other})
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--part", default="1/1", metavar="K/N")
    parser.add_argument("--only", metavar="REGEX")
    parser.add_argument("--show", metavar="NAME")
    parser.add_argument("--app", metavar="FOLDER")
    parser.add_argument("--entia", default=programs.ROOT + "/target/release/entia")
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    parser.add_argument("--seconds", type=int, help="for one program; 120, for an app 300")
    arguments = parser.parse_args()
    arguments.entia = os.path.abspath(arguments.entia)
    arguments.seconds = arguments.seconds or (300 if arguments.app else 120)
    part, parts = map(int, arguments.part.split("/"))
    if arguments.write and (arguments.only or parts > 1):
        parser.error("--write takes every program")

    all_programs = app.programs_of(arguments.app) if arguments.app else sets()
    if arguments.show:
        print(next(p.source for p in all_programs if p.name == arguments.show), end="")
        return 0
    record_path = (arguments.app or HERE) + "/record.txt"
    record = read_record(record_path)
    chosen = [p for p in all_programs if re.search(arguments.only or "", p.name)][part - 1::parts]
    if not chosen:
        parser.error("no such program")

    with tempfile.TemporaryDirectory(prefix="entia-count-") as work:
        found = run_all(chosen, arguments, work, record)
    states = {name: f[0] for name, f in found.items()}
    true_programs = [p for p in chosen if p.true]

    wrong = []
    for program in chosen:
        now, errors, seconds = found[program.name]
        said = "; ".join(f"{e['code']} {e['file'].split('/')[-1]}: {e['message'][:300]}" for e in errors[:3])
        if arguments.only:
            print(f"{now:13} {seconds:6.1f} s  {program.name}{'' if program.true else ' (false)'}  {said}")
        if now == BROKEN:
            wrong.append(f"does not get as far as the proofs: {program.name}: {said}")
        elif not program.true and now == PROVED:
            wrong.append(f"PROVED ALTHOUGH IT IS FALSE: {program.name}")
        elif program.true and not arguments.write and now != record.get(program.name, PROVED):
            wrong.append(f"{now}, was {record.get(program.name, PROVED)}: {program.name}  {said}")
    if not arguments.write:
        # What the record says of the programs there are, written out again: this needs no run.
        said = {p.name: record.get(p.name, PROVED) for p in all_programs}
        if read_text(record_path) != record_text(all_programs, said):
            wrong.append("record.txt is not what --write would write: its numbers or its programs are not those of the sets")

    lines = table(true_programs, states) if true_programs else []
    refused = [states[p.name] != PROVED for p in chosen if not p.true]
    if refused:
        lines.append(f"false ones refused: {sum(refused)} of {len(refused)}")
    print("\n".join(lines))
    for line in wrong:
        print(line)
    if arguments.write:
        # A false promise that is proved, or a program that is no program, goes in no record.
        if not wrong:
            with open(record_path, "w") as file:
                file.write(record_text(all_programs, states))
    elif wrong and not arguments.only:
        print("\nIf this is meant, run count/count.py --write and say in the pull request what changed.")
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        total = re.search(r"^all together.*$", read_text(record_path), re.M)
        with open(summary, "a") as file:
            file.write(f"### What the prover proves of ordinary code, part {arguments.part}\n```\n")
            file.write("\n".join(lines + wrong) + f"\n```\nIn the record: `{total[0] if total else ''}`\n")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
