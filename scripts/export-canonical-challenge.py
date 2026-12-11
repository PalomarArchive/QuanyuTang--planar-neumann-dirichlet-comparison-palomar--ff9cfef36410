#!/usr/bin/env python3
"""Build and export the Challenge with only Lean and Mathlib on the import path."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def primitive_targets(lean_prefix):
    source = (lean_prefix / "src/lean/lake/Lake/CLI/Check.lean").read_text(encoding="utf-8")
    section = re.search(r"^def primitiveTargets[^\n]*\n(.*?)^def ", source, re.M | re.S)
    if section is None:
        raise ValueError("Cannot locate the comparator's primitive declarations in the toolchain.")

    body = re.sub(r"/-.*?-/", "", section.group(1), flags=re.S)
    body = "\n".join(line.split("--", 1)[0] for line in body.splitlines())
    array = re.fullmatch(r"\s*return\s*#\[([^\[\]]*)\]\s*", body)
    if array is None:
        raise ValueError("Unexpected comparator primitive declaration list.")

    names = []
    for entry in array.group(1).split(","):
        if entry.strip():
            match = re.fullmatch(r"``([A-Za-z_][A-Za-z0-9_.']*)", entry.strip())
            if match is None:
                raise ValueError(f"Unexpected comparator primitive declaration: {entry.strip()}")
            names.append(match.group(1))
    if not names or len(set(names)) != len(names):
        raise ValueError("The comparator primitive declaration list is empty or has duplicates.")
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_prefix", type=Path)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--packages-dir", type=Path, default=Path(".lake/packages"))
    args = parser.parse_args()

    config = read_json(Path("comparator.json"))
    module = config["challenge_module"]
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", module) is None:
        raise ValueError(f"Invalid Challenge module name: {module}")
    source = Path(*module.split(".")).with_suffix(".lean")
    output = args.scratch.resolve()
    olean = output / source.with_suffix(".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)

    prefix = args.lean_prefix.resolve()
    packages = args.packages_dir.resolve()
    mathlib_lock = read_json(packages / "mathlib/lake-manifest.json")
    trusted_packages = sorted({"mathlib", *(p["name"] for p in mathlib_lock["packages"])}, key=str.casefold)
    libraries = [prefix / "lib/lean"]
    libraries.extend(packages / name / ".lake/build/lib/lean" for name in trusted_packages)
    trusted_path = [str(path) for path in libraries if path.is_dir()]

    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(trusted_path)
    env.pop("LEAN_SRC_PATH", None)
    suffix = ".exe" if os.name == "nt" else ""
    lean = prefix / "bin" / f"lean{suffix}"
    leanexport = prefix / "bin" / f"leanexport{suffix}"
    axioms = config["permitted_axioms"]
    quotients = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] if "Quot.sound" in axioms else []
    targets = [*quotients, *config["theorem_names"], *axioms, *primitive_targets(prefix),
               *config.get("definition_names", [])]

    print(f"Compiling {source} against Lean and the pinned Mathlib dependencies", flush=True)
    subprocess.run([lean, "-o", olean, source], env=env, check=True)
    env["LEAN_PATH"] = os.pathsep.join([str(output), *trusted_path])
    print(f"Exporting the independently compiled {module}", flush=True)
    with (output / "challenge.jsonl").open("wb") as stream:
        subprocess.run([leanexport, module, "--", *targets], env=env, stdout=stream, check=True)


if __name__ == "__main__":
    main()
