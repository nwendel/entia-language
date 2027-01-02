"""Ordinary ways to write the same thing. For every two forms of one idea: given the one, the
other is proved.

    requires { given: items |> all(lambda q => q.open) }
    ensures { claim: (items |> count(lambda q => not q.open)) = 0 }
"""

import re

from programs import Program

THING = """value Thing {
    key: String
    name: String
    open: Bool
    late: Bool
    price: Int
}
"""

OPEN = "lambda q => q.open"
NOT_OPEN = "lambda q => not q.open"
PRICE = "lambda q => q.price"
KEY = "lambda q => q.key"
IS_Q1 = 'lambda q => q.key = "q1"'


def loop(name, result, test, then, end, start=None, parameters="items: List<Thing>"):
    first = f"    var {start}\n" if start else ""
    return f"""function {name}({parameters}): {result} {{
{first}    for each q in items {{
        if {test} {{
            {then}
        }}
    }}
    return {end}
}}
"""


def returns(name, test, found, other):
    return loop(name, "Bool", test, f"return {found}", other)


def flag(name, test, start, then):
    return loop(name, "Bool", test, f"flag := {then}", "flag", f"flag := {start}")


COUNT_LOOP = loop("countLoop", "Int", "q.open", "found := found + 1", "found", "found := 0")

SUM_LOOP = """function sumLoop(items: List<Thing>): Int {
    var total := 0
    for each q in items {
        total := total + q.price
    }
    return total
}
"""

OPEN_PRICE = """function openPrice(q: Thing): Int {
    if q.open {
        return q.price
    }
    return 0
}
"""

ONE_IF_OPEN = """function oneIfOpen(q: Thing): Int {
    if q.open {
        return 1
    }
    return 0
}
"""

UNIQUE_LOOP = """function uniqueLoop(items: List<Thing>): Bool {
    for each i in 1 to count(items) - 1 {
        for each j in 0 to i - 1 {
            if (items |> at(i)).key = (items |> at(j)).key {
                return false
            }
        }
    }
    return true
}
"""

UNIQUE_SEEN = """function uniqueSeen(items: List<Thing>): Bool {
    var seen: List<String> := []
    for each q in items {
        if seen |> contains(q.key) {
            return false
        }
        seen := seen |> append(q.key)
    }
    return true
}
"""

UNIQUE_FLAG = """function uniqueFlag(items: List<Thing>): Bool {
    var seen: List<String> := []
    var unique := true
    for each q in items {
        if seen |> contains(q.key) {
            unique := false
        }
        seen := seen |> append(q.key)
    }
    return unique
}
"""

ONE_LOOP = """function oneLoop(items: List<Thing>): Bool {
    for each i in 1 to count(items) - 1 {
        for each j in 0 to i - 1 {
            if (items |> at(i)).open and (items |> at(j)).open {
                return false
            }
        }
    }
    return true
}
"""

ONE_FOUND = """function oneFound(items: List<Thing>): Bool {
    var found := false
    for each q in items {
        if q.open {
            if found {
                return false
            }
            found := true
        }
    }
    return true
}
"""

ONE_COUNTED = """function oneCounted(items: List<Thing>): Bool {
    var found := 0
    for each q in items {
        if q.open {
            found := found + 1
        }
        if found > 1 {
            return false
        }
    }
    return true
}
"""

SAME_LOOP = """function sameLoop(items: List<Thing>, others: List<Thing>): Bool {
    if not (count(items) = count(others)) {
        return false
    }
    for each i in 0 to count(items) - 1 {
        if not ((items |> at(i)).key = (others |> at(i)).key) {
            return false
        }
    }
    return true
}
"""

# idea: [(form, condition, the function it calls)]. XS and YS are the lists, `n` any number.
IDEAS = {
    "every": [
        ("all", f"XS |> all({OPEN})"),
        ("not-any-not", f"not (XS |> any({NOT_OPEN}))"),
        ("count=count", f"(XS |> count({OPEN})) = count(XS)"),
        ("count-not=0", f"(XS |> count({NOT_OPEN})) = 0"),
        ("where-not=0", f"count(XS |> where({NOT_OPEN})) = 0"),
        ("where=count", f"count(XS |> where({OPEN})) = count(XS)"),
        ("loop-return", "everyLoop(XS)", returns("everyLoop", "not q.open", "false", "true")),
        ("loop-flag", "everyFlag(XS)", flag("everyFlag", "not q.open", "true", "false")),
        ("select-all", f"XS |> select({OPEN}) |> all(lambda open => open)"),
    ],
    "none": [
        ("all-not", f"XS |> all({NOT_OPEN})"),
        ("not-any", f"not (XS |> any({OPEN}))"),
        ("count=0", f"(XS |> count({OPEN})) = 0"),
        ("where=0", f"count(XS |> where({OPEN})) = 0"),
        ("loop-return", "noneLoop(XS)", returns("noneLoop", "q.open", "false", "true")),
        ("loop-flag", "noneFlag(XS)", flag("noneFlag", "q.open", "true", "false")),
    ],
    "some": [
        ("any", f"XS |> any({OPEN})"),
        ("not-all-not", f"not (XS |> all({NOT_OPEN}))"),
        ("count>=1", f"(XS |> count({OPEN})) >= 1"),
        ("where>=1", f"count(XS |> where({OPEN})) >= 1"),
        ("loop-return", "someLoop(XS)", returns("someLoop", "q.open", "true", "false")),
        ("loop-flag", "someFlag(XS)", flag("someFlag", "q.open", "false", "true")),
        ("firstOrNone", f"(XS |> firstOrNone({OPEN})) is not none"),
        ("select-contains", f"XS |> select({OPEN}) |> contains(true)"),
    ],
    "one": [
        ("count=1", f"(XS |> count({OPEN})) = 1"),
        ("where=1", f"count(XS |> where({OPEN})) = 1"),
        ("loop-count=1", "countLoop(XS) = 1", COUNT_LOOP),
    ],
    "unique": [
        ("areUnique", f"XS |> areUnique({KEY})"),
        ("select-areUnique", f"XS |> select({KEY}) |> areUnique(lambda k => k)"),
        ("each-count=1", "XS |> all(lambda q => (XS |> count(lambda other => other.key = q.key)) = 1)"),
        ("countBy", f"XS |> countBy({KEY}) |> all(lambda counted => counted.count = 1)"),
        ("loop-in-loop", "uniqueLoop(XS)", UNIQUE_LOOP),
        ("loop-seen", "uniqueSeen(XS)", UNIQUE_SEEN),
        ("loop-seen-flag", "uniqueFlag(XS)", UNIQUE_FLAG),
    ],
    "at-most-one": [
        ("count<=1", f"(XS |> count({OPEN})) <= 1"),
        ("where<=1", f"count(XS |> where({OPEN})) <= 1"),
        ("loop-in-loop", "oneLoop(XS)", ONE_LOOP),
        ("loop-found", "oneFound(XS)", ONE_FOUND),
        ("loop-count", "oneCounted(XS)", ONE_COUNTED),
    ],
    "same-keys": [
        ("allPaired", "XS |> allPaired(YS, lambda x, y => x.key = y.key)"),
        ("select=select", f"(XS |> select({KEY})) = (YS |> select({KEY}))"),
        ("loop", "sameLoop(XS, YS)", SAME_LOOP),
    ],
    "key-there": [
        ("contains", f'XS |> select({KEY}) |> contains("q1")'),
        ("any", f"XS |> any({IS_Q1})"),
        ("count>=1", f"(XS |> count({IS_Q1})) >= 1"),
        ("firstOrNone", f"(XS |> firstOrNone({IS_Q1})) is not none"),
        ("loop-return", 'hasLoop(XS, "q1")', loop(
            "hasLoop", "Bool", "q.key = wanted", "return true", "false",
            parameters="items: List<Thing>, wanted: String")),
        ("not-all-not", 'not (XS |> all(lambda q => not (q.key = "q1")))'),
    ],
    "total": [
        ("sum", f"(XS |> sum({PRICE})) = n"),
        ("loop", "sumLoop(XS) = n", SUM_LOOP),
        ("select-sum", f"(XS |> select({PRICE}) |> sum(lambda p => p)) = n"),
        ("two-parts", f"(XS |> where({OPEN}) |> sum({PRICE})) + (XS |> where({NOT_OPEN}) |> sum({PRICE})) = n"),
    ],
    "total-of-some": [
        ("where-sum", f"(XS |> where({OPEN}) |> sum({PRICE})) = n"),
        ("sum-if", "(XS |> sum(openPrice)) = n", OPEN_PRICE),
        ("loop-if", "openLoop(XS) = n", loop(
            "openLoop", "Int", "q.open", "total := total + q.price", "total", "total := 0")),
    ],
    "count": [
        ("count", f"(XS |> count({OPEN})) = n"),
        ("where", f"count(XS |> where({OPEN})) = n"),
        ("loop", "countLoop(XS) = n", COUNT_LOOP),
        ("sum-of-1", "(XS |> sum(oneIfOpen)) = n", ONE_IF_OPEN),
    ],
}

PLACES = {
    "function": "from a `requires` to an `ensures`",
    "inside": "the same of every list inside another list",
    "call": "from a `requires` to what a function that is called needs",
}


def function(name, parameters, requires=None, ensures=None, body="1", result="Int"):
    """A function with one rule in each block that is given."""
    text = f"function {name}({', '.join(parameters)}): {result} {{\n"
    if requires:
        text += f"    requires {{\n        given: {requires}\n    }}\n\n"
    if ensures:
        text += f"    ensures {{\n        claim: {ensures}\n    }}\n\n"
    return text + f"    return {body}\n}}\n"


def names(parameters):
    return ", ".join(p.split(":")[0] for p in parameters)


def program(idea, given, claim, place):
    lists = ["xs: List<Thing>"] + (["ys: List<Thing>"] if "YS" in given[1] else [])
    numbers = ["n: Int"] if re.search(r"\bn\b", given[1]) else []
    spelled = lambda form, of="": form[1].replace("XS", of + "xs").replace("YS", of + "ys")
    declarations = [THING, *dict.fromkeys(given[2:] + claim[2:])]
    if place == "function":
        declarations.append(function("f", lists + numbers, spelled(given), spelled(claim)))
    elif place == "call":
        declarations.append(function("needs", lists + numbers, spelled(claim)))
        call = f"needs({names(lists + numbers)})"
        declarations.append(function("f", lists + numbers, spelled(given), body=call))
    else:
        declarations.append("value Group {\n" + "".join(f"    {l}\n" for l in lists) + "}\n")
        each = lambda form: f"outer |> all(lambda o => {spelled(form, 'o.')})"
        declarations.append(function("f", ["outer: List<Group>"] + numbers, each(given), each(claim)))
    name = f"{idea}/{place}/{given[0]}~{claim[0]}"
    return Program(name, True, "%\n".join(declarations))


def programs():
    return [
        program(idea, given, claim, place)
        for idea, forms in IDEAS.items()
        for place in PLACES
        for given in forms
        for claim in forms
        if given is not claim
    ]
