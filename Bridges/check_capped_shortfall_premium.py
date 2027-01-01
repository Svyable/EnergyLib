# SPDX-License-Identifier: 0BSD
"""Compile, replay, remove one donor declaration, then restore and replay.

Run from the project root under lake env after building the native imports.
Use an isolated directory so no previously compiled bridge can mask a failure.
"""

import os
from pathlib import Path
import re
import subprocess
import tempfile
import sys


MODULES = [
    "MathEconLib.ForMathlib.Analysis.Convex.Hinge",
    "MathEconLib.Probability.FinDist.Basic",
    "MathEconLib.ForMathlib.WeightedSum",
    "MathEconLib.Probability.FinDist.Expect",
    "MathEconLib.Probability.FinDist.IncreasingConcave",
    "MathEconLib.Probability.FinDist.Map",
    "MathEconLib.Probability.FinDist.ShortfallSlack"
]
CLIENT = "Bridges.CapacityCertificate"
NAMESPACE = "EnergyLib.Reliability.CapacityCertificate"
DECLARATIONS = [
    "clipped",
    "tail_split",
    "premium",
    "cost_gap_le",
    "common_knot",
    "sharp_premium",
    "binding_example"
]
REMOVE = "shortfallSlack_const"
MEL = Path("vendor/mel")


def path(module):
    return Path(*module.split("."))


def check(work, *, expansion=False):
    modules = MODULES + [CLIENT] if expansion else MODULES
    client_name = "Bridges.CapExpansion" if expansion else CLIENT
    declarations = [
        "shortageGap", "premium_as_peak", "premium_growth", "expansion_budget_iff",
        "premium_growth_le", "full_growth_iff", "binding_growth"
    ] if expansion else DECLARATIONS
    remove = "sharp_premium" if expansion else REMOVE
    env = dict(os.environ)
    env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
    donor = modules[-1]
    source_root = Path(".") if expansion else MEL
    original = (source_root / path(donor).with_suffix(".lean")).read_text()
    client = path(client_name).with_suffix(".lean").read_bytes()
    if re.search(rb"\b(sorry|admit|sorryAx|native_decide|unsafe|implemented_by)\b|^\s*(axiom|constant)\s", client, re.M):
        raise RuntimeError("Unsupported declaration or proof escape")

    # Pinned FinDist.Basic still uses the old stdSimplex API. MEL's
    # prerequisites report their existing warnings. Keep the donor and
    # new application warning-free and audit the whole proof below.
    def compile_module(module, source, missing=None):
        target = work / path(module)
        target.parent.mkdir(parents=True, exist_ok=True)
        src = target.with_suffix(".lean")
        src.write_bytes(source)
        out = target.with_suffix(".olean")
        out.unlink(missing_ok=True)
        strict = ["-DwarningAsError=true"] if module in (client_name, donor, MODULES[-1]) else []
        result = subprocess.run(
            ["lean", "-R", str(work), "-DautoImplicit=false", *strict,
             "-o", str(out), str(src)], env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(module, "exit", result.returncode, flush=True)
        if result.stdout:
            print(result.stdout, flush=True)
        if missing:
            lines = [s for s in result.stdout.splitlines() if "error" in s.lower()]
            use = next(i for i, line in enumerate(client.decode().splitlines(), 1) if missing in line)
            if (result.returncode != 1 or not lines or missing not in lines[0]
                    or f"{src.name}:{use}:" not in lines[0]
                    or not re.search("unknown|invalid field", lines[0], re.I)):
                raise RuntimeError("Expected a missing declaration at the consumer call")
        else:
            result.check_returncode()

    def replay(module, fresh=False):
        cmd = ["leanchecker"]
        if fresh:
            cmd.append("--fresh")
        else:
            cmd.append("--verbose")
        subprocess.run(cmd + [module], env=env, check=True)

    for module in modules[:-1]:
        compile_module(module, (MEL / path(module).with_suffix(".lean")).read_bytes())
    compile_module(donor, original.encode())
    compile_module(client_name, client)
    audit = work / "Audit.lean"
    names = [NAMESPACE + "." + n for n in declarations]
    audit.write_text(f"import {client_name}\n" + "".join(f"#print axioms {n}\n" for n in names))
    result = subprocess.run(["lean", "-DwarningAsError=true", str(audit)], env=env,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, flush=True)
    result.check_returncode()
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", result.stdout)
    if not names or sorted(n for n, _ in rows) != sorted(names):
        raise RuntimeError("Incomplete axiom audit")
    for n, axioms in rows:
        if set(axioms.replace(",", " ").split()) - {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError((n, axioms))
    replay(client_name)

    if not expansion:
        # The last proof inside the donor also uses the attainment lemma.
        # Change its name throughout that module only. The proofs there are
        # unchanged, but common_knot must fail at the missing external name.
        central = "shortfallSlack_attained"
        print("Hiding", central, "from the unchanged client")
        compile_module(donor, original.replace(central, "internalAttainment").encode())
        replay(donor)
        compile_module(client_name, client, central)

    # Start again from the original bytes for the single-deletion test.
    marker = "theorem " + remove + " "
    if original.count(marker) != 1:
        raise RuntimeError("Unexpected donor declaration")
    start = original.rindex("/--", 0, original.index(marker))
    stop = re.search(r"^(?:/--|end )", original[start + 3:], re.M)
    if not stop:
        raise RuntimeError("Unknown declaration boundary")
    end = start + 3 + stop.start()
    if original[start:end].count("theorem ") != 1:
        raise RuntimeError("Unexpected removal span")
    print("Removing", remove, flush=True)
    compile_module(donor, (original[:start] + original[end:]).encode())
    replay(donor)
    compile_module(client_name, client, remove)
    print("Restoring", remove, flush=True)
    compile_module(donor, original.encode())
    compile_module(client_name, client)
    replay(client_name, fresh=True)
    print("PASS", remove, "required by", client_name, "with", len(names), "named audits")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp), expansion="--expansion" in sys.argv)
