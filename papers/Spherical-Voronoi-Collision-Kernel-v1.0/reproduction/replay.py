"""Replay the finite calculations and compare against archived expectations."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import platform
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
EXPECTED = ROOT / "expected"

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def read_json(path):
    return json.loads(path.read_bytes())

def source_hashes():
    return {
        p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in ROOT.rglob("*") if p.is_file()
    }

def main():
    require(__debug__, "Run without Python optimization.")
    before = source_hashes()
    cases = {}

    def run(script, *arguments):
        start = time.perf_counter()
        proc = subprocess.run(
            [sys.executable, "-E", "-s", "-B", "-X", "utf8", str(ROOT / script), *map(str, arguments)],
            cwd=ROOT, capture_output=True, check=True, encoding="utf-8"
        )
        cases[script] = {
            "seconds": round(time.perf_counter() - start, 6),
            "exit": proc.returncode,
            "stdout_lf_sha256": hashlib.sha256(proc.stdout.encode()).hexdigest(),
            "stderr": proc.stderr,
        }
        return proc.stdout

    boundary = run("boundary_replay.py").splitlines()
    extra = [
        "GLOBAL_VERTEX_TRIPLE_INCIDENCE=48/48",
        "CYCLIC_ORDER_ORIENTATION=PASS",
        "EULER_CHARACTERISTIC=48-72+26=2_PASS",
    ]
    require(boundary[5:8] == extra, "Newer boundary checks differ.")
    require(boundary[:5] + boundary[8:] == (EXPECTED / "boundary.txt").read_text(encoding="utf-8").splitlines(),
            "Archived boundary trace differs.")
    require(sum(line.startswith("BOUNDARY_CYCLE=") for line in boundary) == 26, "Cycle count.")
    require(sum(line.startswith("WALL=") for line in boundary) == 72, "Wall count.")
    diameters = json.loads(run("diameter_replay.py").split("@@JSON@@\n", 1)[1])
    require(diameters == read_json(EXPECTED / "diameter.json"), "Diameter certificate differs.")
    edges = json.loads(run("reconstruct_moments.py"))
    require(edges == read_json(EXPECTED / "edge-ledger.json"), "Moment ledger differs.")
    controls = json.loads(run("check_moments.py"))
    expected_controls = read_json(EXPECTED / "moment-controls.json")
    locator = "A03_analytic_witnesses"
    require(controls.pop(locator) == "See manuscript, limitations. Analytic countermodels, no random sampling.",
            "Unexpected manuscript locator.")
    expected_controls.pop(locator)
    require(controls == expected_controls, "Exact and interval controls differ.")
    with TemporaryDirectory(prefix="spherical-coefficients-") as scratch:
        generated = Path(scratch) / "minpolys.json"
        run("coefficient_minpolys.py", ROOT / "data/comparison-moments.json", generated)
        polynomials = read_json(generated)
        require(polynomials == read_json(EXPECTED / "coefficient-minpolys.json"), "Coefficient checks differ.")
        require(polynomials["all_exact"], "Degree-one polynomial differences must vanish exactly.")
    signs = json.loads(run("sign_and_contraction.py"))
    require(signs == read_json(EXPECTED / "sign-and-contraction.json"), "Sign ledger or contraction differs.")
    require(source_hashes() == before, "Replay tree changed.")
    print(json.dumps({
        "result": "PASS", "python": platform.python_version(), "system": platform.system(),
        "optimized": not __debug__, "archived_boundary_plus_three_checked_lines": True,
        "cells": 26, "vertices": 48, "walls": 72, "directed_incidences": 144,
        "representative_moments": sum(len(face["edges"]) for face in edges["faces"].values()),
        "c1_minimal_polynomials": {key: polynomials[key]["minpoly_of_difference"] for key in ("ss", "mm", "ll", "sm", "sl", "ml")},
        "c2_minimal_polynomial": signs["degree_two_difference_minpoly"],
        "strict_rational_sign_checks": signs["strict_sign_checks"],
        "tree_unchanged": True, "cases": cases
    }, indent=2))

if __name__ == "__main__":
    main()

