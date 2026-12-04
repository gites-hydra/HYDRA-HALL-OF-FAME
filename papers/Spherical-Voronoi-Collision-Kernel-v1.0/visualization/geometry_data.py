
"""Build display geometry from the unchanged exact P1 replay inputs."""
import hashlib
import itertools
import json
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPRO = HERE.parent / "reproduction"
sys.path.insert(0, str(REPRO))
import geometry as exact

EPS = 2e-12
REPRESENTATIVES = {"F": "F5", "E": "E1", "C": "C1"}
COUNTS = {"F": 6, "E": 12, "C": 8}
SIDES = {"F": 8, "E": 4, "C": 6}
BASIS = (1, math.sqrt(2), math.sqrt(3), math.sqrt(6))

def dot(a, b):
    return math.fsum(x*y for x, y in zip(a, b))

def cross(a, b):
    return tuple(a[(k+1)%3]*b[(k+2)%3] - a[(k+2)%3]*b[(k+1)%3] for k in range(3))

def unit(a):
    length = math.hypot(*a)
    return tuple(x/length for x in a)

def angle(a, b):
    return math.atan2(math.hypot(*cross(a, b)), dot(a, b))

def approximate(ray):
    return unit(tuple(dot(c, BASIS) for c in ray))

def basis(site):
    if abs(site[2]) == 1:
        return (1., 0., 0.), (0., site[2], 0.)
    h = unit(cross((0., 0., 1.), site))
    return h, cross(site, h)

def section(polygon, direction_angle, t):
    """Clip the planar line n·z=t against all polygon sides."""
    n = (math.cos(direction_angle), math.sin(direction_angle))
    v = (n[1], -n[0])
    lower, upper = -math.inf, math.inf
    for p, q in zip(polygon, polygon[1:]+polygon[:1]):
        outward = (q[1]-p[1], p[0]-q[0])
        denominator = dot(outward, v)
        numerator = dot(outward, p) - t*dot(outward, n)
        if abs(denominator) < EPS:
            if numerator < -EPS:
                return None
        elif denominator > 0:
            upper = min(upper, numerator/denominator)
        else:
            lower = max(lower, numerator/denominator)
    if lower > upper + EPS:
        return None
    if abs(lower-upper) < EPS:
        lower = upper = (lower+upper)/2
    return tuple(tuple(t*b + s*d for b,d in zip(n,v)) for s in (lower,upper))

def section_length(cut):
    if cut is None:
        return 0.
    return angle(unit((*cut[0], 1)), unit((*cut[1], 1)))

def near(a, b, tol=EPS):
    if abs(a-b) > tol:
        raise ValueError(f"{a} differs from {b} by more than {tol}")

def build():
    packet = REPRO / "data/generator-packet.json"
    trace = REPRO / "expected/boundary.txt"
    diameter_ref = REPRO / "expected/diameter.json"
    sites, rays, cycles, independent = exact.load(packet, trace)
    assert set(independent) == set(REPRESENTATIVES.values())
    vertices = {k: approximate(v) for k, v in rays.items()}
    site_unit = {k: approximate(v) for k, v in sites.items()}
    assert {family: sum(i.startswith(family) for i in sites) for family in COUNTS} == COUNTS
    walls = {}
    cells = {}
    ref = json.loads(diameter_ref.read_bytes())["diameters"]
    for i, cycle in cycles.items():
        labels = [a for _,a,_ in cycle]
        assert len(labels) == SIDES[i[0]]
        u = site_unit[i]
        h,k = basis(u)
        polygon = [(dot(vertices[a], h)/dot(vertices[a],u),
                    dot(vertices[a], k)/dot(vertices[a],u)) for a in labels]
        pairs = [(exact.dot(rays[a], rays[b]), a, b) for a,b in itertools.combinations(labels, 2)]
        min_cos, a, b = pairs[0]
        for c, p, q in pairs[1:]:
            if exact.sign(exact.sub(c, min_cos)) < 0:
                min_cos = c
        diametral = [(a,b) for c,a,b in pairs if c == min_cos]
        d = angle(*(vertices[a] for a in diametral[0]))
        near(d, ref[i[0]]["angle_rad"])
        assert len(diametral) == len(ref[i[0]]["attaining_vertex_pairs"])
        area = 0.
        for neighbor, a, b in cycle:
            p, q = vertices[a], vertices[b]
            wall = tuple(sorted((a,b)))
            walls.setdefault(wall, []).append(i)
            area += 2*math.atan2(dot(u, cross(p,q)), 1 + dot(u,p) + dot(u,q) + dot(p,q))
        cells[i] = {"site": u, "exact_site_times_6": sites[i], "cycle": labels,
                    "neighbors": [j for j,_,_ in cycle], "chart_axes": (h,k),
                    "polygon": polygon, "diameter_rad": d, "area_sr": area,
                    "diametral_pairs": diametral}

    assert len(vertices) == 48 and len(walls) == 72 and all(len(incidence) == 2 for incidence in walls.values())
    assert sum(map(len, walls.values())) == 144
    near(sum(c["area_sr"] for c in cells.values()), 4*math.pi)
    wall_lengths = [angle(vertices[a], vertices[b]) for a,b in walls]
    a,b = math.sqrt(2)-1, math.sqrt(3)-math.sqrt(2)
    R = 1+a*a+b*b
    alpha = [math.acos(x/R) for x in (1+2*a*b, 1+a*a-b*b, 2*a+b*b)]
    assert [sum(abs(length-x) < EPS for length in wall_lengths) for x in alpha] == [24,24,24]
    total = sum(wall_lengths)
    near(total, 24*sum(alpha))
    D = 2*math.atan(math.sqrt(a*a+b*b))
    near(D, cells["F5"]["diameter_rad"])
    near(D, cells["E1"]["diameter_rad"])
    near(cells["C1"]["diameter_rad"], math.acos((3-4*math.sqrt(2)+2*math.sqrt(3))/R))

    north = cells["F5"]["polygon"]
    normal = math.atan2(a,-b)
    n = (math.cos(normal), math.sin(normal))
    H = max(dot(p,n) for p in north)
    assert sum(abs(dot(p,n)-H) < EPS for p in north) == 1
    near(section_length(section(north,normal,0)), D)
    near(section_length(section(north,normal,H)), 0.)
    assert section(north,normal,H+.001) is None
    cuts = [(i/160, section_length(section(north,normal,i/160*H))) for i in range(161)]
    examples = []
    for fraction in (0., .52, .9):
        points = section(north, normal, fraction*H)
        examples.append({"fraction": fraction, "points": points, "length_rad": section_length(points)})

    return {"field_basis": ["1","sqrt(2)","sqrt(3)","sqrt(6)"], "vertex_rays": rays,
            "vertices": vertices, "cells": cells, "representatives": REPRESENTATIVES,
            "class_counts": COUNTS, "walls": [{"endpoints": endpoints, "cells": pair}
                                            for endpoints,pair in sorted(walls.items())],
            "area_sum_sr": sum(c["area_sr"] for c in cells.values()), "L_net_rad": total,
            "D_rad": D, "initial_slope_per_rad": -total/(2*math.pi**2), "wall_classes_rad": alpha,
            "pencil": {"angle_rad": normal, "H": H, "series": cuts, "examples": examples},
            "source_sha256": {p.relative_to(REPRO).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                              for p in (packet,trace,diameter_ref,REPRO/"geometry.py")}}

if __name__ == "__main__":
    (HERE/"geometry.json").write_bytes((json.dumps(build(), sort_keys=True, indent=2) + "\n").encode())
