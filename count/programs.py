"""Writes a small Entia program to a folder, with the imports it needs, and checks it.

A program is a text with its declarations, `%` on a line of its own between them.
"""

import collections
import json
import os
import re
import shutil
import subprocess
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STANDARD = ROOT + "/standard"

# One program of a set. `true`: what it claims holds, so it should be proved.
# A program that is not true is there to be refused.
Program = collections.namedtuple("Program", "name true source")

OPERATOR_NAMES = {
    "+": "plus", "-": "minus", "*": "times", "/": "dividedBy", "=": "equals",
    "<": "lessThan", ">": "greaterThan", "<=": "atMost", ">=": "atLeast",
}
TYPES = ("value", "type", "shape", "effect", "aggregate", "entity", "state", "enumeration")
UNUSED_OR_WRONG_IMPORT = ("E0263", "E0264", "E0265")


def parameter_types(rest):
    """The type names in the parameter list that `rest` starts with, without their arguments."""
    start = rest.index("(")
    depth, parameters, one = 0, [], ""
    for before, char in zip(rest[start - 1:] if start else " " + rest, rest[start:]):
        if char in "(<":
            depth += 1
        elif char == ")" or char == ">" and before != "=":
            depth -= 1
        if depth == 0:
            break
        if char == "," and depth == 1:
            parameters.append(one)
            one = ""
        elif not (char == "(" and depth == 1):
            one += char
    return [re.match(r"\w+", p.split(":", 1)[1].strip())[0] for p in parameters + [one] if p.strip()]


def file_name(declaration):
    """The name a declaration's file must have (SPEC.md §1)."""
    concept, name, rest = re.match(r'(\w+)\s+("[^"]+"|[\w.]+)(.*)', declaration, re.S).groups()
    name = name.strip('"')
    types = parameter_types(rest) if concept in ("function", "operator") else []
    if concept == "operator":
        name = "negate" if name == "-" and len(types) == 1 else OPERATOR_NAMES[name]
    return ".".join([name, concept, *types, "entia"])


def exports(folder):
    """What the files of one folder of `standard` declare: (name, import entry), from their names."""
    out = []
    for file in sorted(os.listdir(folder)):
        if not file.endswith(".entia"):
            continue
        name, concept, *types = file.split(".")[:-1]
        if types[:1] == ["constant"]:
            out.append((concept, f"constant {name}.{concept}"))
        elif concept == "operator":
            symbol = re.search(r'operator ("[^"]+")', open(f"{folder}/{file}").read())[1]
            out.append((None, f"operator {symbol}({', '.join(types)})"))
        elif concept == "function":
            out.append((name, f"function {name}({', '.join(types)})"))
        elif concept in TYPES:
            out.append((name, f"{concept} {name}"))
    return out


def libraries():
    folders = sorted(f for f in os.listdir(STANDARD) if os.path.isdir(f"{STANDARD}/{f}"))
    return [("standard", exports(STANDARD))] + [(f"standard.{f}", exports(f"{STANDARD}/{f}")) for f in folders]


LIBRARIES = libraries()


def imports(declarations, own=()):
    """Every entry of `standard` whose name is in the text, and every operator. What is too many
    is an error of its own, found before anything is proved, and `check` takes it out."""
    text = ""
    for library, entries in LIBRARIES:
        used = [
            entry for name, entry in entries
            if name is None or name not in own and re.search(rf"\b{name}\b", declarations)
        ]
        if used:
            text += f"import {library} {{\n" + "".join(f"    {entry}\n" for entry in used) + "}\n"
    return text


def write(folder, source):
    shutil.rmtree(folder, ignore_errors=True)
    os.makedirs(folder)
    files = {}
    for declaration in re.split(r"^%\n", source, flags=re.M):
        name = file_name(declaration)
        if name in files:
            raise ValueError(f"two declarations for {name}")
        files[name] = declaration
    own = [name.split(".")[0] for name in files if name.split(".")[1] in TYPES]
    files["imports.entia"] = imports(source, own)
    for name, text in files.items():
        with open(f"{folder}/{name}", "w") as file:
            file.write(text)


def without_lines(text, lines):
    """Without these lines (counted from 1), and without an `import` that is empty then."""
    kept = "".join(l for i, l in enumerate(text.splitlines(True), 1) if i not in lines)
    return re.sub(r"import [\w.]+ \{\n\}\n", "", kept)


def run(entia, folder, seconds):
    """The errors of one `entia check`; a single one of its own when it gave no report in time."""
    try:
        done = subprocess.run(
            [entia, "check", folder, "--format", "json"],
            capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=seconds,
        )
    except subprocess.TimeoutExpired:
        return [{"code": "TIMEOUT", "file": "", "message": f"no answer in {seconds} seconds"}]
    try:
        report = json.loads(done.stdout)
    except ValueError:
        return [{"code": "CRASH", "file": "", "message": (done.stderr + done.stdout)[-600:]}]
    errors = [d for d in report["diagnostics"] if d["severity"] == "error"]
    if bool(errors) != (done.returncode != 0):
        said = f"ended with {done.returncode} and {len(errors)} errors: {done.stderr[-600:]}"
        return [{"code": "CRASH", "file": "", "message": said}]
    return errors


def check(entia, folder, seconds):
    """(errors, seconds of the last run), once the imports are right."""
    while True:
        start = time.time()
        errors = run(entia, folder, seconds)
        taken = time.time() - start
        wrong = {}
        for error in errors:
            if error["code"] in UNUSED_OR_WRONG_IMPORT and error["file"].endswith("imports.entia"):
                wrong.setdefault(os.path.join(folder, error["file"]), set()).add(error["span"]["start"]["line"])
        if not wrong:
            return errors, taken
        for path, lines in wrong.items():
            with open(path) as file:
                text = file.read()
            with open(path, "w") as file:
                file.write(without_lines(text, lines))
