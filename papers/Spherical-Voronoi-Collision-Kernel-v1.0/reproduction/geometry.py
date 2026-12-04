# Exact field Q(sqrt2,sqrt3); integral basis coefficients sufficient for scaled rays.
import itertools as it,json,pathlib,math
import dyadic as d
from dyadic import I,require
Z=(0,0,0,0);O=(1,0,0,0);R2=(0,1,0,0);R3=(0,0,1,0)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return add(a,neg(b))
def mul(a,b):
 c=[0]*4
 for i,x in enumerate(a):
  for j,y in enumerate(b):
   c[i^j]+=x*y*(2 if i&j&1 else 1)*(3 if i&j&2 else 1)
 return tuple(c)
def times(a,n):return tuple(n*x for x in a)
S=1<<160
B=[(S,S)]+[(math.isqrt(k*S*S),math.isqrt(k*S*S)+1) for k in (2,3,6)]
def sign(a):
 if a==Z:return 0
 l=sum(x*(v[0] if x>=0 else v[1]) for x,v in zip(a,B))
 h=sum(x*(v[1] if x>=0 else v[0]) for x,v in zip(a,B))
 require(l>0 or h<0,'unresolved exact field sign')
 return 1 if l>0 else -1
def vd(a,b):return tuple(sub(x,y) for x,y in zip(a,b))
def vn(a):return tuple(neg(x) for x in a)
def dot(a,b):
 z=Z
 for x,y in zip(a,b):z=add(z,mul(x,y))
 return z
def cross(a,b):return tuple(sub(mul(a[(k+1)%3],b[(k+2)%3]),mul(a[(k+2)%3],b[(k+1)%3])) for k in range(3))
def scaled(q):
 n=sum(x*x for x in q);b={1:times(O,6),2:times(R2,3),3:times(R3,2)}[n];return tuple(times(b,x) for x in q)
def toI(a):
 r=[I(1),I(2).sqrt(),I(3).sqrt(),I(6).sqrt()]
 return sum(x*y for x,y in zip(a,r))
def iv(v):return tuple(toI(x) for x in v)
def load(packet,record):
 rows=json.loads(packet.read_bytes())['vectors'];ids=[x['id'] for x in rows];raw={x['id']:tuple(x['raw']) for x in rows}
 require(set(raw.values())==set(it.product((-1,0,1),repeat=3))-{(0,0,0)} and len(ids)==26,'carrier')
 U={i:scaled(raw[i]) for i in ids}
 require(all(dot(U[i],U[i])==times(O,36) and all(sign(sub(times(O,36),dot(U[i],U[j])))>0 for j in ids if i!=j) for i in ids),'strict centers')
 a=sub(R2,O);b=sub(R3,R2)
 rays=set(tuple(times(p[k],s[k]) for k in range(3)) for p in it.permutations((O,a,b)) for s in it.product((-1,1),repeat=3))
 require(len(rays)==48,'orbit')
 V={};C={i:set() for i in ids}
 for v in sorted(rays):
  vals={i:dot(U[i],v) for i in ids};best=ids[0]
  for i in ids:
   if sign(sub(vals[i],vals[best]))>0:best=i
  active=tuple(i for i in ids if sign(sub(vals[best],vals[i]))==0)
  require(len(active)==3 and {i[0] for i in active}==set('FEC'),'active triple')
  label='V_'+'_'.join(active);require(label not in V,'unique triple');V[label]=v
  for i in active:C[i].add(label)
 cycles={};cur=None
 for line in record.read_text(encoding='utf-8').splitlines():
  if line.startswith('CELL='):cur=line.split()[0].split('=')[1]
  if line.startswith('BOUNDARY_CYCLE='):
   edges=[]
   for item in line.split('=',1)[1].split(';'):
    j,ab=item.split(':');a,b=ab.split('->');edges.append((j,a,b))
   cycles[cur]=edges
 require(set(cycles)==set(ids),'cycles')
 walls={}
 for i,edges in cycles.items():
  require(len(edges)=={'F':8,'E':4,'C':6}[i[0]] and {a for j,a,b in edges}==C[i],'cycle vertices')
  require(len(set(j for j,a,b in edges))==len(edges),'one use')
  for k,(j,a,b) in enumerate(edges):
   require(b==edges[(k+1)%len(edges)][1] and a!=b,'closure')
   require(j in a.split('_')[1:] and j in b.split('_')[1:],'active facet')
   require(dot(vd(U[i],U[j]),V[a])==Z and dot(vd(U[i],U[j]),V[b])==Z,'orthogonal')
   require(sign(dot(U[i],cross(V[a],V[b])))>0,'orientation')
   require(sign(dot(U[i],vd(U[j],U[i])))<0,'outward')
   walls.setdefault(tuple(sorted((i,j))),[]).append((a,b))
 require(len(walls)==72 and all(len(x)==2 and x[0]==x[1][::-1] for x in walls.values()),'wall opposite')
 # Exhaustive independent plane-pair enumeration for each orbit representative.
 # Signed permutations carry these three cells onto all 26; gnomonic section bounded
 # since at a feasible ray max dot >= max coordinate abs >= norm/sqrt(3).
 independent={}
 for i in ('F5','E1','C1'):
  got={}
  for j,k in it.combinations([j for j in ids if j!=i],2):
   v=cross(vd(U[i],U[j]),vd(U[i],U[k]))
   if v==(Z,Z,Z):continue
   for q in (v,vn(v)):
    signs=[sign(dot(vd(U[i],U[l]),q)) for l in ids]
    if min(signs)<0:continue
    active=tuple(l for l,s in zip(ids,signs) if s==0)
    label='V_'+'_'.join(active)
    require(label in V and cross(q,V[label])==(Z,Z,Z) and sign(dot(q,V[label]))>0,'pair match')
    got[label]=q
  require(set(got)==C[i],'exhaustion')
  # derive adjacent cycle independently from shared active competitor, then orient.
  cur=min(got);seq=[cur];prev=None
  while True:
   ns=[b for b in got if b!=cur and len(set(cur.split('_')[1:])&set(b.split('_')[1:]))==2 and b!=prev]
   if prev is None:
    ns=[b for b in ns if sign(dot(U[i],cross(got[cur],got[b])))>0]
   require(len(ns)==1,'independent cycle')
   nxt=ns[0]
   if nxt==seq[0]:break
   require(nxt not in seq,'early cycle');seq.append(nxt);prev,cur=cur,nxt
  require(len(seq)==len(got),'surface cycle coverage')
  independent[i]=[got[x] for x in seq]
 return U,V,cycles,independent
