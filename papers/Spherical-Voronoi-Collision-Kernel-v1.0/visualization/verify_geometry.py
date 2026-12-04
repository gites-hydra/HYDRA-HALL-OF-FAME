
"""Independent floating display checks, not a proof or interval replay."""
import itertools
import json
import math
from collections import Counter

from geometry_data import HERE, EPS, angle, build, cross, dot, near, section, section_length, unit

def independent_cut(polygon, direction, offset):
    """Intersect the pole plane against spherical cell-side planes."""
    rays = [unit((*p,1.)) for p in polygon]
    pole = (math.cos(direction),math.sin(direction),-offset)
    candidates = []
    for p,q in zip(rays,rays[1:]+rays[:1]):
        pside,qside = dot(p,pole),dot(q,pole)
        if abs(pside) <= EPS:
            candidates.append(p)
        if abs(qside) <= EPS:
            candidates.append(q)
        if pside*qside < -EPS**2:
            root = unit(cross(pole,cross(p,q)))
            candidates.append(root if root[2] > 0 else tuple(-v for v in root))
    return max((angle(p,q) for p,q in itertools.combinations(candidates,2)),default=0.)

def verify():
    data = json.loads((HERE/"geometry.json").read_bytes())
    assert data == json.loads(json.dumps(build())), "regeneration differs"
    vertices=data["vertices"]
    coverage=Counter()
    tests=0
    worst=0.
    for family,i in data["representatives"].items():
        polygon = data["cells"][i]["polygon"]
        for direction in [k*math.pi/12 for k in range(24)]:
            n=(math.cos(direction),math.sin(direction))
            bounds=[dot(p,n) for p in polygon]
            offsets=[min(bounds)-.01,min(bounds),min(bounds)*.7,0,max(bounds)*.7,max(bounds),max(bounds)+.01]
            for t in offsets:
                cut=section(polygon,direction,t)
                value=section_length(cut)
                independent=independent_cut(polygon,direction,t)
                near(value,independent,2e-10)
                near(value,section_length(section(polygon,direction+math.pi,-t)),2e-10)
                worst=max(worst,abs(value-independent))
                if cut:
                    for p in cut:
                        near(dot(p,n),t)
                        for a,b in zip(polygon,polygon[1:]+polygon[:1]):
                            if (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0]) < -EPS:
                                raise ValueError("Section endpoint outside the polygon")
                    assert value <= data["cells"][i]["diameter_rad"] + EPS
                    coverage["tangencies" if value < EPS else "positive"] += 1
                else:
                    coverage["misses"] += 1
                tests += 1
    for wall in data["walls"]:
        a,b = (vertices[v] for v in wall["endpoints"])
        for v in (a,b):
            near(math.hypot(*v),1.)
            u,w = (data["cells"][i]["site"] for i in wall["cells"])
            near(dot(v,u),dot(v,w))
            assert all(dot(v,u) >= dot(v,c["site"])-EPS for c in data["cells"].values())
    # Test every edge's projection in two antipodal views. The horizon cut
    # (when needed) must split the original minor arc angle.
    f = unit((1.37,-2.14,3.03))
    right=unit(cross((0,0,1),f))
    up=cross(f,right)
    apparent=Counter()
    for wall in data["walls"]:
        p,q=(vertices[v] for v in wall["endpoints"])
        a,b=dot(p,f),dot(q,f)
        if a*b < 0:
            s=a/(a-b)
            h=unit(tuple((1-s)*x+s*y for x,y in zip(p,q)))
            near(dot(h,f),0.)
            near(math.hypot(dot(h,right),dot(h,up)),1.)
            near(angle(p,h)+angle(h,q),angle(p,q))
            apparent["both hemispheres"]+=1
        else:
            apparent["one hemisphere"]+=1
    print(json.dumps({"section_cases":tests,"coverage":coverage,"max_radian_difference":worst,
                      "projection_wall_coverage":apparent,"vertices":len(vertices),
                      "walls":len(data["walls"]),"directed_incidences":sum(len(c["cycle"]) for c in data["cells"].values()),
                      "cells":data["class_counts"],"area_sum_sr":data["area_sum_sr"],
                      "wall_length_rad":data["L_net_rad"]},indent=2))

if __name__ == "__main__":
    verify()
