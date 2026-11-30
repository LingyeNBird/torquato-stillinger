#!/usr/bin/env bash
set -euo pipefail

# Sequential, low-memory single-module verification for TorquatoStillinger.
# Safe on memory-constrained Linux / WSL2 machines (max 2 threads, 8 GB RAM cap via lakefile.toml).

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

export PATH="${HOME}/.elan/bin:${HOME}/.local/bin:${PATH}"

MODULES=(
  "TorquatoStillinger.Defs"
  "TorquatoStillinger.Geometry"
  "TorquatoStillinger.Packing"
  "TorquatoStillinger.Saturation"
  "TorquatoStillinger.Stress"
  "TorquatoStillinger.Jamming"
  "TorquatoStillinger.NonHyperuniform"
  "TorquatoStillinger.Main"
  "TorquatoStillinger.NonPisot.Constants"
  "TorquatoStillinger.NonPisot.Substitution"
  "TorquatoStillinger.NonPisot.RowCount"
  "TorquatoStillinger.NonPisot.BlockReduce"
  "TorquatoStillinger.NonPisot.Supertile"
  "TorquatoStillinger.NonPisot.CertBase"
  "TorquatoStillinger.NonPisot.Certificates"
  "TorquatoStillinger.NonPisot.Occurrences"
  "TorquatoStillinger.NonPisot.CountBounds"
  "TorquatoStillinger.NonPisot.Main"
  "TorquatoStillinger.NonPisot.Repetitive"
  "TorquatoStillinger.NonPisot.PackingRepetitive"
  "TorquatoStillinger.Pisot.Sawtooth"
  "TorquatoStillinger.Pisot.VdC"
  "TorquatoStillinger.Pisot.Chord"
  "TorquatoStillinger.Pisot.Rows"
  "TorquatoStillinger.Pisot.HorizInt"
  "TorquatoStillinger.Pisot.Horizontal"
  "TorquatoStillinger.Pisot.ChordCalc"
  "TorquatoStillinger.Pisot.Vertical"
  "TorquatoStillinger.Pisot.Abel"
  "TorquatoStillinger.Pisot.VerticalMain"
  "TorquatoStillinger.Pisot.Criterion"
  "TorquatoStillinger.Pisot.Instances"
  "TorquatoStillinger.Pisot.Reduction"
  "TorquatoStillinger.Pisot.FibSubst"
  "TorquatoStillinger.Pisot.FibTwoSided"
  "TorquatoStillinger.Pisot.Periodic"
  "TorquatoStillinger.Pisot.Local"
  "TorquatoStillinger.Pisot.PeriodDoubling"
  "TorquatoStillinger.Pisot.ProfileTools"
  "TorquatoStillinger.Pisot.PDGap"
  "TorquatoStillinger.Pisot.PDBound"
  "TorquatoStillinger.Pisot.PDVariance"
  "TorquatoStillinger.Pisot.PDFinal"
  "TorquatoStillinger.Pisot.PDMain"
  "TorquatoStillinger.Pisot.VarUpper"
  "TorquatoStillinger.Pisot.NonPisotOrder"
  "TorquatoStillinger.Pisot.PDOrder"
  "TorquatoStillinger.Pisot.BVRiemann"
  "TorquatoStillinger.Pisot.PDSharp"
  "TorquatoStillinger.Pisot.PDSharpMain"
  "TorquatoStillinger.Pisot.PisotRate"
  "TorquatoStillinger.Pisot.FibRate"
  "TorquatoStillinger.Pisot.PisotRateLog"
  "TorquatoStillinger.Laminate3D.Subst"
  "TorquatoStillinger.Laminate3D.Closed"
  "TorquatoStillinger.Laminate3D.Window"
  "TorquatoStillinger.Laminate3D.Kernel"
  "TorquatoStillinger.Laminate3D.FixedPoint"
  "TorquatoStillinger.Laminate3D.Vertical"
  "TorquatoStillinger.Laminate3D.Planes"
  "TorquatoStillinger.Laminate3D.Model"
  "TorquatoStillinger.Laminate3D.Main"
  "TorquatoStillinger.Kendall.VdCGen"
  "TorquatoStillinger.Kendall.DiskFT"
  "TorquatoStillinger.Kendall.Slices"
  "TorquatoStillinger.Kendall.Unfold"
  "TorquatoStillinger.Kendall.Crystal"
  "TorquatoStillinger.Kendall.Coeff"
  "TorquatoStillinger.Kendall.Parseval"
  "TorquatoStillinger.Kendall.Box"
  "TorquatoStillinger.Kendall.LargeSieve"
  "TorquatoStillinger.Kendall.HorizLS"
  "TorquatoStillinger.Kendall.Ball3"
  "TorquatoStillinger.Kendall.Horiz3"
  "TorquatoStillinger.Laminate3DTM.VerticalTM"
  "TorquatoStillinger.Laminate3DTM.Model"
  "TorquatoStillinger.Laminate3DTM.Bridge"
  "TorquatoStillinger.Laminate3DTM.Main"
  "TorquatoStillinger.Laminate3D.PlaneKendall"
  "TorquatoStillinger.Laminate3DQ2.Subst"
  "TorquatoStillinger.Laminate3DQ2.Closed"
  "TorquatoStillinger.Laminate3DQ2.Window"
  "TorquatoStillinger.Laminate3DQ2.FixedPoint"
  "TorquatoStillinger.Laminate3DQ2.Vertical"
  "TorquatoStillinger.Laminate3DQ2.Model"
  "TorquatoStillinger.Laminate3DQ2.Main"
)

echo "=== 1. Hygiene check (no sorry / admit / custom axiom / unsafe / native_decide) ==="
if grep -rnE '^\s*(axiom\b|unsafe\b)|\bsorry\b|\badmit\b|\bnative_decide\b|\bimplemented_by\b' \
    TorquatoStillinger/ TorquatoStillinger.lean \
    | grep -vE '^[^:]+:[0-9]+:\s*(--|/-|##|#|.*Zero `sorry`)'; then
  echo "ERROR: Forbidden token detected!"
  exit 1
fi
echo "Hygiene check PASSED."

echo "=== 2. Sequential single-module Lean 4 build ==="
for mod in "${MODULES[@]}"; do
  echo "Building ${mod} ..."
  lake --old build "${mod}"
done

echo "=== 3. Pure-kernel axiom audit (Audit.lean) ==="
AUDIT_OUT="$(lake --old env lean -M 7168 -j 2 Audit.lean)"
echo "${AUDIT_OUT}"

if echo "${AUDIT_OUT}" | grep -qE 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'; then
  echo "ERROR: Non-standard axiom detected in Audit.lean!"
  exit 1
fi

COUNT="$(echo "${AUDIT_OUT}" | grep -c 'depends on axioms:')"
echo "Axiom audit PASSED (${COUNT} declarations verified, standard axioms only)."
