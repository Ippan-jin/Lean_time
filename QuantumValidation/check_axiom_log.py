#!/usr/bin/env python3
"""Validate `#print axioms` output against Lean's standard logical axioms."""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path


STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("log", type=Path)
    parser.add_argument("--allow", action="append", default=[])
    args = parser.parse_args()

    text = args.log.read_text(encoding="utf-8")
    reports = re.findall(r"depends on axioms:\s*\[(.*?)\]", text, flags=re.DOTALL)
    axiom_free_reports = re.findall(r"does not depend on any axioms", text)

    if not reports and not axiom_free_reports:
        print(f"{args.log}: no #print axioms report found", file=sys.stderr)
        return 2

    allowed = STANDARD_AXIOMS | set(args.allow)
    observed: set[str] = set()
    for report in reports:
        observed.update(name.strip() for name in report.split(",") if name.strip())

    forbidden = sorted(observed - allowed)
    if forbidden:
        print(
            f"{args.log}: non-standard proof dependencies: "
            + ", ".join(forbidden),
            file=sys.stderr,
        )
        return 2

    rendered = ", ".join(sorted(observed)) if observed else "none"
    print(
        f"axiom audit: {len(reports) + len(axiom_free_reports)} declaration(s), "
        f"standard-only dependencies ({rendered})"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
