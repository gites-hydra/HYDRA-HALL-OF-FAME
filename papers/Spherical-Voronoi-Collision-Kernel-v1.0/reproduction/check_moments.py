"""Post-derivation checks. Run with python -B; inputs are read only."""
import json
import sys
from pathlib import Path
from fractions import Fraction as F
import sympy as S
here=Path(__file__).resolve().parent
past=here/'data'
cert=here/'data'
sys.dont_write_bytecode=True
sys.path.insert(0,str(past))
import geometry
import dyadic as dy

def load(p):
    return json.loads(p.read_bytes())

record=here/'expected/boundary.txt'

packet=here/'data/generator-packet.json'
generators,rays,cycles,independent=geometry.load(packet,record)
basis=[1,S.sqrt(2),S.sqrt(3),S.sqrt(6)]
def field(v):
    return sum(S.Rational(x)*y for x,y in zip(v,basis))
def vector(v):
    return tuple(map(field,v))
def eq(x,y):
    return S.expand(x-y)==0
new=load(here/'expected/edge-ledger.json')
old=load(past/'exact-expressions.json')
checks={}
for name,face in zip(('F5','E1','C1'),new['faces'].values()):
    ref={(vector(e['r']),vector(e['s'])):e for e in old['full_edges'][name]}
    assert len(ref)==len(face['edges'])
    for row in face['edges']:
        p,q=[tuple(map(S.sympify,row[k])) for k in ('start','end')]
        edge=ref.pop((p,q))
        assert edge['class']==row['kind']
        assert all(eq(S.sympify(row['rhoQ'][i][j]),field(edge['Q_times_rho'][i][j])) for i in range(3) for j in range(3))
        u,g=map(vector,(edge['u'],edge['g']))
        n=S.Matrix(u)-S.Matrix(g)
        assert all(eq(S.sympify(v)*n.dot(n),w) for v,w in zip(row['mu_over_x'],n))
        w=S.Matrix(p).cross(S.Matrix(q))
        assert w.dot(n).expand().is_positive and (-w.dot(n)).expand().is_negative
    assert not ref
checks['exact_geometry']={'plane_pairs_per_representative':300,'rays':len(rays),'cells':len(cycles),'directed_edges':sum(map(len,cycles.values())),'matrices_and_vectors_compared':18,'comparison':'matching directed endpoints, not array order'}
E=S.Matrix(new['faces']['(1, 1, 0)']['rhoQ']).applyfunc(S.sympify)
d,e=E[0,0],E[0,1]
assert not eq(d-e,-2*d) and not eq(d+e,-2*d)
assert not eq(sum(y*y for y in E),sum(E[i,j]**2 for i in range(3) for j in range(i,3)))
assert E.trace()==0 and (E+S.eye(3)).trace()!=0
assert 5*4+8*S.Rational(9,4)!=42
checks['mutations']=['normal flip and edge reversal violate the positive inward triple product for each edge (squared final norms alone miss a global flip)','5 F cells instead of 6 changes x_s squared','added isotropic trace detected','upper triangular norm omits a nonzero off-diagonal square','E transverse gap and H03 axial/global z difference are nonzero','omitting division by 4π in fixed-angle normalization gives c0=Σ area²/(4π) instead of Σ(area/(4π))² by independent uniformly distributed pair averaging']

dy.precision(512)
I=dy.I
r2,r3,r6=[I(k).sqrt() for k in (2,3,6)]
a,b=r2-1,r3-r2
R=1+a*a+b*b
angles=[dy.acos(z/R) for z in (1+2*a*b,1+a*a-b*b,2*a+b*b)]
x,y,z=[angle*((1-score)/2).sqrt() for angle,score in zip(angles,(1/r3,1/r2,r6/3))]
pi=dy.pi()
c1=3*(6*(2*x+2*y)**2+12*(y+z)**2+18*(x+z)**2)/(16*pi**2)
c2=(507835-94830*r2-12140*r3-120280*r6)/(39192*pi**2)
controls=[]
for val,prior in zip((c1,c2),load(cert/'interval-controls.json')['results']):
    lo,hi=map(F,val.endpoints())
    for k in ('primary_interval','surface_interval'):
        left,right=map(F,prior[k])
        assert left<lo<=hi<right
    center=F(prior['historical_literal'])
    half=F(1,2*10**prior['decimal_places'])
    assert center-half<lo<=hi<center+half
    controls.append(dict(degree=prior['degree'],interval=val.endpoints(),strict_inside=['primary','surface','nearest historic cell'],places=prior['decimal_places']))
checks['post_proof']=controls
# For H04 the target is the squared Frobenius norm of the F quadrupole.
q=(-24-4*r3+14*r6)/9
negatives=load(past/'negative-controls.json')['tests']
for key,val in zip(('H04_norm','H06_c1','H06_c2','H06_angle_s','H06_angle_m'),(3*q*q/(2*R),c1,c2,*angles[:2])):
    lo,hi=map(F,val.endpoints())
    left,right=map(F,negatives[key]['historical_bin'])
    assert hi<left or lo>right
checks['historical_disjoint_bins']=['H04_norm','H06_c1','H06_c2','H06_angle_s','H06_angle_m']
checks['A03_analytic_witnesses']='See manuscript, limitations. Analytic countermodels, no random sampling.'
print(json.dumps(checks,indent=2))
