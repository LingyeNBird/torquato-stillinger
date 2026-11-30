"""Convert Lean files to the Lean module system: `module` header, `public import`, and an
`@[expose] public section` after the import block (all declarations public with exposed bodies)."""
import sys, re, pathlib
for path in sys.argv[1:]:
    p = pathlib.Path(path); src = p.read_text().splitlines()
    if src and src[0].strip() == "module":
        continue
    out = ["module", ""]; i = 0; last_import = -1
    # keep leading blank/comment lines before imports? (none in this project: imports are first)
    while i < len(src) and (src[i].startswith("import ") or src[i].strip() == ""):
        if src[i].startswith("import "):
            out.append("public " + src[i]); last_import = len(out) - 1
        else:
            out.append(src[i])
        i += 1
    if last_import >= 0:
        out = out[:last_import + 1] + ["", "@[expose] public section", ""] + out[last_import + 1:]
    else:
        out += ["@[expose] public section", ""]
    out += src[i:]
    p.write_text("\n".join(out) + "\n")
