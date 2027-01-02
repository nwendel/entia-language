"""What a check on the result of `select`, `where`, `sum` or `areUnique` says of the original
list, and back: every row in every place, with what is read of an item (its key, whether it is
open) written as a lambda, as a function of its own, or given as a parameter.

    requires { given: count(xs |> where(isOpen)) = 0 }
    ensures { claim: not (xs |> any(isOpen)) }

Some rows claim what is not so. They must be refused.
"""

import re

from programs import Program
from rewrites import THING, function, names

# What the rows read of an item: its type, its field, and the function's name.
READ = {
    "KEY": ("String", "key", "keyOf"),
    "NAME": ("String", "name", "nameOf"),
    "OPEN": ("Bool", "open", "isOpen"),
    "LATE": ("Bool", "late", "isLate"),
    "PRICE": ("Int", "price", "priceOf"),
}
ANY_READ = "|".join(READ)
TYPES = {"xs": "List<Thing>", "ys": "List<Thing>", "i": "Int", "j": "Int", "n": "Int", "x": "Thing"}

UNIQUE = "xs |> select(KEY) |> areUnique(lambda k => k)"
SAME_KEYS = "(xs |> select(KEY)) = (ys |> select(KEY))"
TWO_PLACES = "i >= 0 and i < count(xs) and j >= 0 and j < count(xs) and not (i = j)"
DIFFER = f"{TWO_PLACES} implies not (KEY(XSi) = KEY(XSj))"
SAME_AT = "i >= 0 and i < count(xs) and i < count(ys) implies KEY(XSi) = KEY(YSi)"
NOT_NEGATIVE = "xs |> all(lambda q => PRICE(q) >= 0)"

# (name, true, given, claim, what it takes beside xs). XSi is `xs |> at(i)`.
ROWS = [
    ("1a-unique-positions", True, UNIQUE, DIFFER, "i j"),
    ("1b-unique-areUnique", True, UNIQUE, "xs |> areUnique(KEY)", ""),
    ("1c-areUnique-unique", True, "xs |> areUnique(KEY)", UNIQUE, ""),
    ("1d-areUnique-positions", True, "xs |> areUnique(KEY)", DIFFER, "i j"),
    ("1x-other-field", False, UNIQUE, "xs |> areUnique(NAME)", ""),
    ("2a-same-count", True, SAME_KEYS, "count(xs) = count(ys)", "ys"),
    ("2b-same-key-at", True, SAME_KEYS, SAME_AT, "ys i"),
    ("2c-allPaired", True, SAME_KEYS, "xs |> allPaired(ys, lambda x, y => KEY(x) = KEY(y))", "ys"),
    ("2d-allPaired-back", True, "xs |> allPaired(ys, lambda x, y => KEY(x) = KEY(y))", SAME_KEYS, "ys"),
    ("2x-same-items", False, SAME_KEYS, "xs = ys", "ys"),
    ("3a-contains-any", True, 'xs |> select(KEY) |> contains("q1")', 'xs |> any(lambda q => KEY(q) = "q1")', ""),
    ("3b-any-contains", True, 'xs |> any(lambda q => KEY(q) = "q1")', 'xs |> select(KEY) |> contains("q1")', ""),
    ("3x-all", False, 'xs |> select(KEY) |> contains("q1")', 'xs |> all(lambda q => KEY(q) = "q1")', ""),
    ("4a-none-notany", True, "count(xs |> where(OPEN)) = 0", "not (xs |> any(OPEN))", ""),
    ("4b-none-allnot", True, "count(xs |> where(OPEN)) = 0", "xs |> all(lambda q => not OPEN(q))", ""),
    ("4c-notany-none", True, "not (xs |> any(OPEN))", "count(xs |> where(OPEN)) = 0", ""),
    ("4d-allnot-none", True, "xs |> all(lambda q => not OPEN(q))", "count(xs |> where(OPEN)) = 0", ""),
    ("4x-empty", False, "count(xs |> where(OPEN)) = 0", "count(xs) = 0", ""),
    ("5a-full-all", True, "count(xs |> where(OPEN)) = count(xs)", "xs |> all(OPEN)", ""),
    ("5b-all-full", True, "xs |> all(OPEN)", "count(xs |> where(OPEN)) = count(xs)", ""),
    ("5x-any", False, "count(xs |> where(OPEN)) = count(xs)", "xs |> any(OPEN)", ""),
    ("6a-where-any", True, "xs |> where(OPEN) |> any(LATE)", "xs |> any(lambda q => OPEN(q) and LATE(q))", ""),
    ("6b-any-where", True, "xs |> any(lambda q => OPEN(q) and LATE(q))", "xs |> where(OPEN) |> any(LATE)", ""),
    ("6x-all", False, "xs |> where(OPEN) |> any(LATE)", "xs |> all(OPEN)", ""),
    ("7a-sum-notneg", True, NOT_NEGATIVE, "(xs |> sum(PRICE)) >= 0", ""),
    ("7b-sum-where", True, NOT_NEGATIVE, "(xs |> where(OPEN) |> sum(PRICE)) <= (xs |> sum(PRICE))", ""),
    ("7c-split-count", True, "count(xs) >= 0",
     "count(xs |> where(OPEN)) + count(xs |> where(lambda q => not OPEN(q))) = count(xs)", ""),
    ("7d-append", True, "(xs |> sum(PRICE)) = n", "(xs |> append(x) |> sum(PRICE)) = n + PRICE(x)", "n x"),
    ("7x-sum-positive", False, NOT_NEGATIVE, "(xs |> sum(PRICE)) >= 1", ""),
    ("7y-where-same", False, NOT_NEGATIVE, "(xs |> where(OPEN) |> sum(PRICE)) = (xs |> sum(PRICE))", ""),
]

PLACES = {
    "1-function": "from a `requires` to an `ensures`",
    "2-value": "from a value's `invariants` to a function that reads the value",
    "2-read": "the same of a value that is read out of a list",
    "3-inside": "the same of every list inside another list",
    "3-deep": "and inside another one",
    "4-call": "from a `requires` to what a function that is called needs",
    "5-action": "from the `requires` of an action and a constructor to an `invariants`",
}


def spelled(text, form, prefix=""):
    """A row's given or claim as Entia: `KEY(q)` is `q.key` or `keyOf(q)`, and `KEY` by itself
    `lambda q => q.key` or `keyOf`. `prefix` goes before the lists (`o.xs`)."""
    text = re.sub(r"\b(xs|ys)\b", prefix + r"\1", text)
    place = lambda m: f"{prefix}{m[1].lower()} |> at({m[2]})"
    if form == "lambda":
        text = re.sub(rf"\b({ANY_READ})\((\w+)\)", lambda m: f"{m[2]}.{READ[m[1]][1]}", text)
        text = re.sub(rf"\b({ANY_READ})\b", lambda m: f"lambda q => q.{READ[m[1]][1]}", text)
        return re.sub(r"\b(XS|YS)([ij])\b", lambda m: f"({place(m)})", text)
    text = re.sub(rf"\b({ANY_READ})\b", lambda m: READ[m[1]][2], text)
    return re.sub(r"\b(XS|YS)([ij])\b", place, text)


def read_functions(read):
    return [function(READ[r][2], ["q: Thing"], body=f"q.{READ[r][1]}", result=READ[r][0]) for r in read]


def program(row, place, form, claim_form=None):
    """None where the place cannot say the row: an invariant has no positions and no parameters."""
    name, true, given, claim, extra = row
    claim_form = claim_form or form
    lists = ["xs: List<Thing>"] + (["ys: List<Thing>"] if "ys" in extra.split() else [])
    others = [f"{w}: {TYPES[w]}" for w in extra.split() if w != "ys"]
    read = [r for r in READ if re.search(rf"\b{r}\b", given + claim)]
    declarations = [THING]
    if {form, claim_form} != {"lambda"}:
        declarations += read_functions(read)
    # A function that takes a function is proved once for each use (SPEC.md §7.39.6), and never
    # without one: so it has a caller, `use`, that gives it the program's own functions.
    taken = [f"{READ[r][2]}: function(Thing): {READ[r][0]}" for r in read] if form == "parameter" else []

    def add_caller(parameters, requires):
        if taken:
            call = f"f({names(parameters)}, {names(taken)})"
            declarations.append(function("use", parameters, requires, body=call))

    if place == "1-function":
        parameters, requires = lists + others, spelled(given, form)
        declarations.append(function("f", parameters + taken, requires, spelled(claim, claim_form)))
        add_caller(parameters, requires)
    elif place in ("2-value", "2-read"):
        box = "box." if place == "2-value" else "(boxes |> at(p))."
        fields = lists + [o for o in others if re.search(rf"\b{names([o])}\b", given)]
        text = "".join(f"    {f}\n" for f in fields + taken)
        text += f"\n    invariants {{\n        given: {spelled(given, form)}\n    }}\n"
        declarations.append(f"value Box {{\n{text}}}\n")
        body = spelled(claim, claim_form, box)
        for field in [f for f in fields if f in others] + taken:
            body = re.sub(rf"\b{names([field])}\b", box + names([field]), body)
        rest = [o for o in others if o not in fields]
        if place == "2-value":
            declarations.append(function("f", ["box: Box"] + rest, ensures=body))
        else:
            there = "p >= 0 and p < count(boxes)"
            declarations.append(function("f", ["boxes: List<Box>", "p: Int"] + rest, there, body))
    elif place in ("3-inside", "3-deep"):
        declarations.append("value Group {\n" + "".join(f"    {l}\n" for l in lists) + "}\n")
        if place == "3-inside":
            outer, each = "outer: List<Group>", "outer |> all(lambda o => {})"
        else:
            declarations.append("value Region {\n    groups: List<Group>\n}\n")
            outer, each = "regions: List<Region>", "regions |> all(lambda r => r.groups |> all(lambda o => {}))"
        parameters, requires = [outer] + others, each.format(spelled(given, form, "o."))
        ensures = each.format(spelled(claim, claim_form, "o."))
        declarations.append(function("f", parameters + taken, requires, ensures))
        add_caller(parameters, requires)
    elif place == "4-call":
        parameters, requires = lists + others, spelled(given, form)
        declarations.append(function("needs", parameters + taken, spelled(claim, claim_form)))
        call = f"needs({names(parameters + taken)})"
        declarations.append(function("f", parameters + taken, requires, body=call))
        add_caller(parameters, requires)
    else:
        if others or taken:
            return None
        declarations += order_of_lists(lists, spelled(given, form), spelled(claim, claim_form))
    way = form if form == claim_form else "mixed"
    return Program(f"{name}/{place}/{way}", true, "%\n".join(declarations))


def order_of_lists(lists, given, claim):
    fields = "".join(f"    {l}\n" for l in lists)
    requires = f"    requires {{\n        given: {given}\n    }}\n\n"
    words = names(lists).split(", ")
    return [
        f"aggregate Order {{\n    identity number: Int\n{fields}\n    invariants {{\n        claim: {claim}\n    }}\n}}\n",
        f"action Order.replace({', '.join(lists)}) {{\n{requires}" + "".join(f"    self.{w} := {w}\n" for w in words) + "}\n",
        f"constructor Order.create({', '.join(['number: Identity<Order>'] + lists)}) {{\n{requires}"
        "    return Order {\n        number := number\n" + "".join(f"        {w} := {w}\n" for w in words) + "    }\n}\n",
    ]


def first_program(place, form):
    """3c: the list has the key, so `first`, which needs an item that passes, may be called."""
    has_key = 'xs |> select(KEY) |> contains("q1")'
    first = 'xs |> first(lambda q => KEY(q) = "q1")'
    taken = ["keyOf: function(Thing): String"] if form == "parameter" else []
    declarations = [THING] + (read_functions(["KEY"]) if form != "lambda" else [])
    if place == "2-value":
        fields = "".join(f"    {f}\n" for f in ["xs: List<Thing>"] + taken)
        invariants = f"\n    invariants {{\n        given: {spelled(has_key, form)}\n    }}\n"
        declarations.append(f"value Box {{\n{fields}{invariants}}}\n")
        body = spelled(first, form, "box.")
        if taken:
            body = body.replace("keyOf", "box.keyOf")
        declarations.append(function("f", ["box: Box"], body=body, result="Thing"))
    else:
        if place == "1-function":
            parameter, given, body, result = "xs: List<Thing>", spelled(has_key, form), spelled(first, form), "Thing"
        else:
            declarations.append("value Group {\n    xs: List<Thing>\n}\n")
            parameter, result = "outer: List<Group>", "List<Thing>"
            given = f"outer |> all(lambda o => {spelled(has_key, form, 'o.')})"
            body = f"outer |> select(lambda o => {spelled(first, form, 'o.')})"
        declarations.append(function("f", [parameter] + taken, given, body=body, result=result))
        if taken:
            call = f"f({names([parameter])}, keyOf)"
            declarations.append(function("use", [parameter], given, body=call, result=result))
    return Program(f"3c-first/{place}/{form}", True, "%\n".join(declarations))


def order_program(change, true, form):
    """7e, 7f: an action changes one line of an order, or adds one, and keeps its total right."""
    price = "lambda line => line.price" if form == "lambda" else "priceOf"
    declarations = ["entity Line {\n    identity number: Int\n    price: Int\n}\n"]
    if form == "named":
        declarations.append(function("priceOf", ["line: Line"], body="line.price"))
    declarations.append(f"""aggregate Order {{
    identity number: Int
    lines: List<Line>
    total: Int

    invariants {{
        total: total = (lines |> sum({price}))
    }}
}}
""")
    declarations.append("""constructor Order.create(number: Identity<Order>) {
    return Order {
        number := number
        lines := []
        total := 0
    }
}
""")
    declarations.append("""constructor Line.create(number: Identity<Line>, price: Int) {
    return Line {
        number := number
        price := price
    }
}
""")
    if change:
        total = "self.total - line.price + price" if true else "self.total + price"
        declarations.append(f"""action Order.reprice(number: Identity<Line>, price: Int) {{
    for each line in self.lines {{
        if line.number = number {{
            self.total := {total}
            line.price := price
        }}
    }}
}}
""")
    added = "line.price" if true or change else "1"
    declarations.append(f"""action Order.add(line: Line) {{
    self.lines.append(line)
    self.total := self.total + {added}
}}
""")
    name = f"7{'e' if change else 'f'}{'' if true else 'x'}-{'change' if change else 'append'}-line"
    return Program(f"{name}/5-action/{form}", true, "%\n".join(declarations))


def programs():
    out = []
    for row in ROWS:
        out += [program(row, place, form) for place in PLACES for form in ("lambda", "named", "parameter")]
        # A row that reads nothing in its given is the same program as the named one.
        if re.search(rf"\b({ANY_READ})\b", row[2]):
            out.append(program(row, "1-function", "lambda", "named"))
    out += [first_program(place, form) for place in ("1-function", "2-value", "3-inside") for form in ("lambda", "named", "parameter")]
    out += [order_program(change, true, form) for change in (True, False) for true in (True, False) for form in ("lambda", "named")]
    return [p for p in out if p]
