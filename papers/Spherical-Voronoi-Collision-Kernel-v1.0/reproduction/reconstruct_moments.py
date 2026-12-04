"""Generate oriented faces from the ternary sites and orbit, with exact comparisons."""
import itertools as it
import json
from functools import lru_cache
from pathlib import Path
import sympy as S

@lru_cache(None)
def red(x):
    return S.expand(S.radsimp(S.expand(x)))

def dot(u,v):
    return red(sum(x*y for x,y in zip(u,v)))

def cross(u,v):
    return tuple(red(u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3]) for i in range(3))

def vec(u):
    return S.Matrix(u)

def strings(m):
    return [[str(x) for x in row] for row in m.tolist()]

s2,s3=S.sqrt(2),S.sqrt(3)
a,b=s2-1,s3-s2
R=red(1+a*a+b*b)
sites={}
for g in it.product(range(-1,2),repeat=3):
    if any(g):
        sites[g]=tuple(red(x/S.sqrt(sum(t*t for t in g))) for x in g)
rays=sorted({tuple(red(x*t) for x,t in zip(p,sg)) for p in it.permutations((1,a,b)) for sg in it.product((-1,1),repeat=3)},key=str)
ties={}
for p in rays:
    scores={g:dot(p,u) for g,u in sites.items()}
    assert all((1-z).is_nonnegative for z in scores.values())
    ties[p]={g for g,z in scores.items() if z==1}
    assert len(ties[p])==3
assert len(rays)==48
dots=[red(z/R) for z in (1+2*a*b,1+a*a-b*b,2*a+b*b)]
gram=S.zeros(3)
norm=0
ledger={}
for rep,n,k in [((0,0,1),6,8),((1,1,0),12,4),((1,1,1),8,6)]:
    u=sites[rep]
    vertices=[p for p in rays if rep in ties[p]]
    successor={}
    for p,q in it.permutations(vertices,2):
        others=(ties[p]&ties[q])-{rep}
        if others and dot(cross(p,q),u).is_positive:
            assert len(others)==1 and p not in successor
            successor[p]=(q,others.pop())
    p=vertices[0]
    start=p
    rows=[]
    vectors=S.zeros(3)
    tensor=S.zeros(3)
    for i in range(k):
        q,neighbor=successor[p]
        h=vec(u)-vec(sites[neighbor])
        w=vec(cross(p,q))
        assert cross(w,h)==(0,0,0) and dot(w,h).is_positive
        j=dots.index(red(dot(p,q)/R))
        expected=[1/s3,1/s2,S.sqrt(6)/3][j]
        assert red(dot(u,sites[neighbor])-expected)==0
        v=h.applyfunc(lambda y:red(y/dot(h,h)))
        vectors[:,j]+=v
        end=vec(p)+vec(q)
        piece=((w*end.T+end*w.T)/(6*(R+dot(p,q)))).applyfunc(red)
        tensor+=piece
        rows.append(dict(start=list(map(str,p)),end=list(map(str,q)),neighbor=neighbor,kind="sml"[j],mu_over_x=list(map(str,v)),rhoQ=strings(piece)))
        p=q
        assert (p==start)==(i==k-1)
    assert len(vertices)==len(successor)==k
    tensor=tensor.applyfunc(red)
    vectors=vectors.applyfunc(red)
    assert tensor.trace().expand()==0
    gram+=n*vectors.T*vectors
    norm+=n*sum(y*y for y in tensor)
    ledger[str(rep)]=dict(edges=rows,mu_columns=strings(vectors),rhoQ=strings(tensor))
gram=gram.applyfunc(red)
value=red(15*norm/(32*R))
assert gram==S.Matrix([[42,24,18],[24,36,12],[18,12,30]])
assert red(39192*value-(507835-94830*s2-12140*s3-120280*s2*s3))==0
result=dict(faces=ledger,gram=strings(gram),R_inverse=str(red(1/R)),pi_squared_c2=str(value))
print(json.dumps(result,indent=2))
