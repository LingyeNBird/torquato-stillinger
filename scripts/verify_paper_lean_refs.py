#!/usr/bin/env python3
"""Static read-only cross-checker for Lean 4 identifiers cited in paper/.

Verifies (without invoking Lean or Lake):
1. Every Lean identifier referenced via \\leanid{...} (or \\leanid[...]{...})
   and every explicit TorquatoStillinger.<ident> mention in paper/**/*.tex
   exists as a genuine declaration in TorquatoStillinger/, Challenge.lean,
   or Solution.lean.
2. All declarations audited in Audit.lean appear in paper/**/*.tex
   (specifically in the Appendix Lean ledger).
3. All compared theorems listed in comparator.json appear in paper/**/*.tex.
"""

from __future__ import annotations

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PAPER_DIR = ROOT / "paper"
LIB_DIR = ROOT / "TorquatoStillinger"

DECL_RE = re.compile(
    r"^(?:@\[[^\]]+\]\s+)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom)\s+"
    r"([A-Za-z0-9_.'\u0370-\u03ff\u1f00-\u1fff]+)"
)
NS_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)")
END_RE = re.compile(r"^end\s+([A-Za-z0-9_.]+)")
AUDIT_RE = re.compile(r"^#print\s+axioms\s+(\S+)")

# Matches \leanid{foo} and \leanid[display]{foo}
LEANID_RE = re.compile(r"\\leanid(?:\[[^\]]*\])?\{([^{}]+)\}")
# Matches explicit TorquatoStillinger.foo (excluding wildcard TorquatoStillinger.*)
EXPLICIT_TS_RE = re.compile(
    r"(?<![A-Za-z0-9_.])TorquatoStillinger\.([A-Za-z0-9_.'\u0370-\u03ff]+)"
)


def strip_tex_comments(text: str) -> str:
    """Remove TeX line comments (unescaped % to end of line)."""
    cleaned = []
    for line in text.splitlines():
        out = []
        escaped = False
        for ch in line:
            if ch == "%" and not escaped:
                break
            escaped = (ch == "\\") and not escaped
            out.append(ch)
        cleaned.append("".join(out))
    return "\n".join(cleaned)


def index_lean_declarations() -> tuple[dict[str, list[str]], set[str]]:
    """Statically parse declarations and namespaces from TorquatoStillinger/, Challenge.lean, Solution.lean."""
    lean_files = sorted(LIB_DIR.rglob("*.lean")) + [
        ROOT / "Challenge.lean",
        ROOT / "Solution.lean",
    ]
    index: dict[str, list[str]] = {}
    namespaces: set[str] = set()
    for path in lean_files:
        rel = str(path.relative_to(ROOT))
        ns_stack: list[str] = []
        for raw_line in path.read_text(encoding="utf-8").splitlines():
            line = raw_line.strip()
            m_ns = NS_RE.match(line)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                namespaces.add(".".join(ns_stack))
                continue
            m_end = END_RE.match(line)
            if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
                ns_stack.pop()
                continue
            m_decl = DECL_RE.match(line)
            if m_decl:
                name = m_decl.group(1)
                full = ".".join(ns_stack + [name]) if ns_stack else name
                index.setdefault(full, []).append(rel)
    return index, namespaces


def parse_audit_declarations() -> list[str]:
    """Extract all declarations audited with #print axioms in Audit.lean."""
    decls: list[str] = []
    for line in (ROOT / "Audit.lean").read_text(encoding="utf-8").splitlines():
        m = AUDIT_RE.match(line.strip())
        if m:
            decls.append(m.group(1))
    return decls


def parse_comparator_theorems() -> list[str]:
    """Extract compared theorem names from comparator.json."""
    data = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    return list(data.get("theorem_names", []))


def resolve_identifier(ident: str, decl_index: dict[str, list[str]]) -> str | None:
    """Resolve an identifier (qualified or under TorquatoStillinger.) in decl_index."""
    if ident in decl_index:
        return ident
    prefixed = f"TorquatoStillinger.{ident}"
    if prefixed in decl_index:
        return prefixed
    return None


def main() -> int:
    decl_index, namespaces = index_lean_declarations()
    audit_decls = parse_audit_declarations()
    comparator_decls = parse_comparator_theorems()

    errors: list[str] = []

    # 1. Sanity check Audit.lean and comparator.json against Lean sources
    for d in audit_decls:
        if d not in decl_index:
            errors.append(f"[Audit.lean] Audited declaration not found in index: {d}")
    for d in comparator_decls:
        if d not in decl_index:
            errors.append(f"[comparator.json] Compared theorem not found in index: {d}")

    # 2. Scan all paper/**/*.tex files
    tex_files = sorted(PAPER_DIR.rglob("*.tex"))
    if not tex_files:
        print("ERROR: No .tex files found under paper/", file=sys.stderr)
        return 1

    cited_resolved: set[str] = set()
    total_refs = 0

    for tex_path in tex_files:
        rel_tex = str(tex_path.relative_to(ROOT))
        raw_lines = tex_path.read_text(encoding="utf-8").splitlines()
        for lineno, raw_line in enumerate(raw_lines, start=1):
            line = strip_tex_comments(raw_line)
            for m in LEANID_RE.finditer(line):
                ident = m.group(1).strip()
                total_refs += 1
                resolved = resolve_identifier(ident, decl_index)
                if resolved is None:
                    errors.append(f"[{rel_tex}:{lineno}] Unresolved \\leanid{{{ident}}}")
                else:
                    cited_resolved.add(resolved)
            for m in EXPLICIT_TS_RE.finditer(line):
                ident = f"TorquatoStillinger.{m.group(1).rstrip('.')}"
                # Skip module-like file names and declared namespaces
                if ident.endswith(".lean") or ident in namespaces:
                    continue
                total_refs += 1
                resolved = resolve_identifier(ident, decl_index)
                if resolved is None:
                    errors.append(f"[{rel_tex}:{lineno}] Unresolved explicit ref {ident}")
                else:
                    cited_resolved.add(resolved)

    # 3. Check 100% coverage of Audit.lean and comparator.json in the paper
    missing_audit = [d for d in audit_decls if d not in cited_resolved]
    for d in missing_audit:
        errors.append(f"[Coverage] Audited declaration missing from paper: {d}")

    missing_comp = [d for d in comparator_decls if d not in cited_resolved]
    for d in missing_comp:
        errors.append(f"[Coverage] Comparator theorem missing from paper: {d}")

    if errors:
        print(f"FAILED: {len(errors)} error(s) detected:", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    print("OK: Static Lean reference verification passed with 0 errors.")
    print(f"  Lean declarations indexed : {len(decl_index)}")
    print(f"  TeX files scanned         : {len(tex_files)}")
    print(f"  Total Lean refs checked   : {total_refs}")
    print(f"  Unique declarations cited : {len(cited_resolved)}")
    print(f"  Audit.lean coverage       : {len(audit_decls)}/{len(audit_decls)} (100%)")
    print(f"  Palomar comparator surface: {len(comparator_decls)}/{len(comparator_decls)} (100%)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
