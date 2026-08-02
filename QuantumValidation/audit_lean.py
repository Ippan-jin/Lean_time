#!/usr/bin/env python3
"""Find Lean proof holes and axiom declarations outside comments and strings."""

from __future__ import annotations

import argparse
import re
import sys
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Finding:
    kind: str
    name: str
    path: Path
    line: int


def strip_comments_and_strings(source: str) -> str:
    """Replace comments and string contents with spaces while preserving lines."""
    output = list(source)
    index = 0
    block_depth = 0
    in_line_comment = False
    in_string = False
    escaped = False

    while index < len(source):
        char = source[index]
        pair = source[index : index + 2]

        if in_line_comment:
            if char == "\n":
                in_line_comment = False
            else:
                output[index] = " "
            index += 1
            continue

        if block_depth:
            if pair == "/-":
                output[index] = output[index + 1] = " "
                block_depth += 1
                index += 2
            elif pair == "-/":
                output[index] = output[index + 1] = " "
                block_depth -= 1
                index += 2
            else:
                if char != "\n":
                    output[index] = " "
                index += 1
            continue

        if in_string:
            if char != "\n":
                output[index] = " "
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                in_string = False
            index += 1
            continue

        if pair == "--":
            output[index] = output[index + 1] = " "
            in_line_comment = True
            index += 2
        elif pair == "/-":
            output[index] = output[index + 1] = " "
            block_depth = 1
            index += 2
        elif char == '"':
            output[index] = " "
            in_string = True
            index += 1
        else:
            index += 1

    return "".join(output)


def line_number(source: str, offset: int) -> int:
    return source.count("\n", 0, offset) + 1


def scan_file(path: Path) -> list[Finding]:
    source = path.read_text(encoding="utf-8")
    code = strip_comments_and_strings(source)
    findings: list[Finding] = []

    axiom_pattern = re.compile(
        r"(?m)^[ \t]*(?:(?:private|protected|noncomputable)[ \t]+)*"
        r"axiom[ \t]+([^\s:({]+)"
    )
    for match in axiom_pattern.finditer(code):
        findings.append(
            Finding("axiom", match.group(1), path, line_number(code, match.start()))
        )

    for match in re.finditer(r"(?<![\w.])(sorry|admit)(?![\w.])", code):
        findings.append(
            Finding("hole", match.group(1), path, line_number(code, match.start()))
        )

    return findings


def lean_files(roots: list[Path]) -> list[Path]:
    files: list[Path] = []
    for root in roots:
        if root.is_file() and root.suffix == ".lean":
            files.append(root)
            continue
        for path in root.rglob("*.lean"):
            if any(part in {".git", ".lake"} for part in path.parts):
                continue
            files.append(path)
    return sorted(set(files))


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("roots", nargs="+", type=Path)
    parser.add_argument("--allow-axiom", action="append", default=[])
    parser.add_argument("--fail-on-findings", action="store_true")
    args = parser.parse_args()

    findings = [
        finding
        for path in lean_files(args.roots)
        for finding in scan_file(path)
    ]
    allowed_axioms = set(args.allow_axiom)
    violations = [
        finding
        for finding in findings
        if finding.kind != "axiom" or finding.name not in allowed_axioms
    ]

    if not findings:
        print("proof-integrity scan: no axiom declarations or proof holes")
    else:
        for finding in findings:
            allowance = (
                " (allowed)"
                if finding.kind == "axiom" and finding.name in allowed_axioms
                else ""
            )
            print(
                f"{finding.path}:{finding.line}: "
                f"{finding.kind} {finding.name}{allowance}"
            )
        print(
            "proof-integrity scan: "
            f"{len(findings)} finding(s), {len(violations)} policy violation(s)"
        )

    if args.fail_on_findings and violations:
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
