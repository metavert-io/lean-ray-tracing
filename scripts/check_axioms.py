#!/usr/bin/env python3
"""Print the axioms of the headline theorems and fail on anything nonstandard.

Run from the repository root after `lake build`:

    python3 scripts/check_axioms.py              # every target below
    python3 scripts/check_axioms.py Halton Rays  # only targets whose module contains one of these texts

For each module the script writes a small Lean file that imports it and asks `#print axioms` for each of
its targets, runs that file with `lake env lean`, and accepts only the axioms propext, Classical.choice and
Quot.sound. `sorryAx`, a new `axiom` or `Lean.ofReduceBool` (native_decide) would show up in the list and
fail the check, and so would a target that no longer exists.
"""
import os
import re
import subprocess
import sys
import tempfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# (module, theorem): one or more headline theorems of each toolkit.
TARGETS = [
    ("RayTracing.Rays", "Rays.four_lit_faces"),
    ("RayTracing.Rays", "Rays.mt_hit_iff"),
    ("RayTracing.RigidMotions", "RigidMotions.quatMat_surjective"),
    ("RayTracing.PlanarGraphs", "PlanarGraphs.not_isPlaneDrawing_K5"),
    ("RayTracing.PlanarGraphs", "PlanarGraphs.not_isPlaneDrawing_K33"),
    ("RayTracing.SphereGeometry", "SphereGeometry.arrangement_six_pieces"),
    ("RayTracing.SphereGeometry", "SphereGeometry.not_isSphereDrawing_K5"),
    ("RayTracing.Refraction", "Refraction.not_rayEquationFromSnell"),
    ("RayTracing.ConfocalQuadrics", "Sol35017.jacobi_system"),
    ("RayTracing.Discrepancy", "Discrepancy.schmidt_anchored"),
    ("RayTracing.Halton", "Halton.halton_discrepancy"),
    ("RayTracing.Illumination", "Illumination.levi_full"),
    ("RayTracing.SolidAngle", "SolidAngle.girard"),
    ("RayTracing.SolidAngle", "SolidAngle.van_oosterom_strackee"),
    ("RayTracing.SolidAngle", "SolidAngle.Simplex.minSolidAngle_bounds"),
    ("RayTracing.SolidAngle", "SolidAngle.Simplex.lower_order_attained"),
    ("RayTracing.SolidAngle", "SolidAngle.Simplex.upper_order_attained"),
    ("RayTracing.PolytopeEuler", "PolytopeEuler.euler"),
    ("RayTracing.PolytopeEuler", "PolytopeEuler.descartes_polyhedron"),
    ("RayTracing.PolytopeEuler", "PolytopeEuler.defect_pos"),
    ("RayTracing.SmoothIllumination", "SmoothIllumination.smooth_illumination_exact"),
    ("RayTracing.SmoothIllumination", "SmoothIllumination.boltyanski"),
    ("RayTracing.SmoothIllumination", "SmoothIllumination.coveredBy_iff_illuminated"),
]


def marker(i):
    return f"<<AXIOM_REPORT_{i}>>"


def check_module(module, theorems):
    """Return [(theorem, ok, detail)] for the theorems of one module."""
    lines = [f"import {module}", ""]
    for i, theorem in enumerate(theorems):
        lines += [f'#print "{marker(i)}"', f"#print axioms {theorem}"]
    lines.append("")
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write("\n".join(lines))
        path = f.name
    try:
        run = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True, cwd=ROOT)
    finally:
        os.unlink(path)
    log = run.stdout + run.stderr
    if run.returncode != 0 or re.search(r":\d+:\d+: error", log):
        return [(t, False, "does not compile:\n" + log[-3000:]) for t in theorems]
    results = []
    for i, theorem in enumerate(theorems):
        start = log.find(marker(i))
        if start < 0:
            results.append((theorem, False, "no axiom report:\n" + log[-3000:]))
            continue
        end = log.find(marker(i + 1), start)
        part = log[start + len(marker(i)):end if end >= 0 else len(log)]
        name = re.escape("'" + theorem + "'")
        if re.search(name + r" does not depend on any axioms", part):
            results.append((theorem, True, "no axioms"))
            continue
        m = re.search(name + r" depends on axioms: \[(.*?)\]", part, re.S)
        if not m:
            results.append((theorem, False, "no axiom report:\n" + part[-3000:]))
            continue
        axioms = [a.strip() for a in m.group(1).replace("\n", " ").split(",") if a.strip()]
        bad = sorted(set(axioms) - ALLOWED)
        text = "[" + ", ".join(axioms) + "]"
        results.append((theorem, not bad, text if not bad else text + "  NOT ALLOWED: " + ", ".join(bad)))
    return results


def main():
    only = sys.argv[1:]
    targets = [t for t in TARGETS if not only or any(o in t[0] for o in only)]
    if not targets:
        print("no target matches", only)
        return 2
    modules = []
    for module, _ in targets:
        if module not in modules:
            modules.append(module)
    failed = 0
    for module in modules:
        theorems = [t for m, t in targets if m == module]
        for theorem, ok, detail in check_module(module, theorems):
            print(f"{'ok  ' if ok else 'FAIL'} {module:30} {theorem:46} {detail}", flush=True)
            failed += not ok
    print(f"\n{len(targets) - failed} of {len(targets)} targets use only propext, Classical.choice, Quot.sound.")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
