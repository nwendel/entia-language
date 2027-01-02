"""The rewrites of an app: each of its own rules and functions written in another ordinary way,
one at a time, in the whole app. For an app that is kept outside this repository.

The folder has the app in `program/`, and in `rewrites.json` what to change:
[{ "name": ..., "file": ..., "from": ..., "to": ... }].
"""

import collections
import json
import os
import re
import shutil

import programs


class Rewrite(collections.namedtuple("Rewrite", "name true source folder file before after")):
    def write(self, work):
        shutil.rmtree(work, ignore_errors=True)
        shutil.copytree(self.folder, work)
        path = os.path.join(work, self.file)
        with open(path) as file:
            text = file.read()
        if self.before not in text:
            raise ValueError(f"{self.name}: {self.file} does not have what it rewrites")
        text = text.replace(self.before, self.after, 1)
        with open(path, "w") as file:
            file.write(text)
        add_imports(os.path.join(os.path.dirname(path), "imports.entia"), text)


def add_imports(path, declaration):
    """What the new text may use of `standard`; `programs.check` takes out what it does not."""
    with open(path) as file:
        text = file.read()
    for header, entries in re.findall(r"^(import [\w.]+ \{\n)((?:    .*\n)+)\}", programs.imports(declaration), re.M):
        new = "".join(l for l in entries.splitlines(True) if l.strip().split()[0] in ("function", "operator") and l not in text)
        if new:
            text = text.replace(header, header + new) if header in text else f"{header}{new}}}\n{text}"
    with open(path, "w") as file:
        file.write(text)


def programs_of(folder):
    with open(folder + "/rewrites.json") as file:
        return [
            Rewrite(f"app/{r['name']}", True, r["to"] + "\n", folder + "/program", r["file"], r["from"], r["to"])
            for r in json.load(file)
        ]
