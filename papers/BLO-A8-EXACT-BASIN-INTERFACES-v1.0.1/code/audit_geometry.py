# Portable adaptation of the historical ROLE16 verifier; not a new independent review.
import pathlib as pl,json,hashlib,datetime as dt,csv,gzip,platform,sys,os
if not __debug__: raise RuntimeError('Do not run with -O: assertions are verification gates')
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS','BLIS_NUM_THREADS'):os.environ[key]='1'
import numpy as np
P=pl.Path
root=P(__file__).resolve().parents[1]
data=root/'data'
if len(sys.argv)!=2: raise SystemExit('Usage: script.py NEW_OR_EMPTY_OUTPUT_DIRECTORY')
out=P(sys.argv[1]).resolve()
if out==root or root in out.parents: raise SystemExit('Output must be outside the immutable package')
out.mkdir(parents=True,exist_ok=True)
def read(p):return json.loads(p.read_text('utf-8-sig'))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write(n,v):
 with (out/n).open('x',encoding='utf-8') as f:f.write(v if isinstance(v,str) else json.dumps(v,indent=2)+'\n')
def file(n):
 if n=='BANKS.npz':return next(sorted(data.glob('models/S*/BANKS.npz')).__iter__())
 return data/'grid'/n
sys.stdout.reconfigure(encoding='utf-8')
z0=data/'p0';z1=data/'p1';face=data/'face';full=data/'full';sec=data/'section'
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations,product
def lines(d,pat):
 p=next(d.glob(pat))
 with (gzip.open(p,'rt') if p.suffix=='.gz' else p.open()) as f:return [json.loads(s) for s in f]
pts=np.load(file('00-A5O-POINTS.npy'),mmap_mode='r',allow_pickle=False)
with gzip.open(file('01-A5O-POINT-LEDGER.csv.gz'),'rt') as f: ledger=list(csv.DictReader(f))
reg={r['point_id']:r for r in lines(z1,'10-MR*')}
wit={r['point_id']:r for r in lines(z0,'02-MR*')}
def bits(a):return np.packbits(a).tobytes().hex()
def box(i):
 return [(Q(x)+Q(e['lo']),Q(x)+Q(e['hi']),e['hi_closed']) for x,e in zip(pts[i],reg[i]['endpoints'])]
def arr(v):return np.array([Q(z) for z in v],object)
def records(d):return read(next(d.glob('02-*.json')))['records']
def vertices(raw):return [tuple(map(Q,v)) for v in raw]
def limits(x):return [(l,h) for l,h,_ in x]
def floorfloat(v):
 f=float(v);f=np.nextafter(f,-np.inf) if Q(f)>v else f
 assert Q(f)<=v<Q(np.nextafter(f,np.inf));return f
def ceilfloat(v):return -floorfloat(-v)
pairs={r['pair_id']:r for r in read(file('01-A5M-FROZEN-PAIRS.json'))}; patches=read(file('03-A5O-FROZEN-PATCHES.json'))['patches']
with gzip.open(next(full.glob('03-*.gz')),'rt') as f:hist=list(csv.DictReader(f))
seen=set();ext=0;sections=records(sec);domains=records(full)
for idx,(f,patch) in enumerate(zip(records(face),patches),1):
 A,B=f['nonpositive_id'],f['positive_id']; axis=f['axis_zero_based'];q=Q(f['q']); a,b=box(A),box(B)
 assert all(reg[A][k]==reg[B][k]==patch[k] for k in ('seed','test_index')) and reg[A]['label']==f['wall_label']!=reg[B]['label']
 assert a[axis][1]==b[axis][0]==q and a[axis][2]
 intersect=[(max(l,L),min(h,H)) for (l,h,_),(L,H,_) in zip(a,b)]
 assert sum(l<h for l,h in intersect)==63 and intersect==vertices(f['face_closed_bounds'])
 clipped=[(max(-1,l),min(1,h)) for l,h in intersect];assert clipped==vertices(f['face_U1_closed_bounds'])
 left,right=arr(pts[f['left_id']]),arr(pts[f['right_id']]);lam=(q-left[axis])/(right[axis]-left[axis]);z=left+lam*(right-left)
 assert 0<lam<1 and lam==Q(f['chord_lambda_left_to_right']) and all(z==arr(f['chord_intersection']))
 gaps=[q-max(-1,a[axis][0]),min(1,b[axis][1])-q]+[v for k,(l,h) in enumerate(clipped) if k!=axis for v in (z[k]-l,h-z[k])]
 assert min(gaps)==Q(f['local_open_cube_radius'])>0
 sa,sb=wit[A]['symbols'],wit[B]['symbols'];t=next(j for j in range(257) if sa[j]!=sb[j])
 assert int(sa[t],16)^int(sb[t],16)==1<<(63-axis) and t==f['first_divergence_t']<min(reg[A]['J'],reg[B]['J'])
 assert [t,'PREFIX_NONPOS_CLOSED'] in reg[A]['endpoints'][axis]['hi_act'] and [t,'PREFIX_POS_STRICT'] in reg[B]['endpoints'][axis]['lo_act']
 pair=pairs[patch['pair_id']];sv=[]
 for side in ['rare','common']:
  p=pair[side];rng=np.random.default_rng([20261123,patch['seed'],patch['test_index'],2,p['source_A5i_block']]);sv.append(rng.uniform(-1,1,(256,64))[p['source_A5i_start']])
 vl,vr=sv; fd=vr-vl; norm=np.linalg.norm(fd);unit=fd/norm
 rng=np.random.default_rng([20261122,5,14,patch['pair_id'],patch['source_left_i']])
 for di in (1,2):
  k=2*(idx-1)+di-1;s=sections[k];u=domains[k];assert s['patch_index']==u['patch_index']==idx and s['direction_index']==u['direction_index']==di
  raw=rng.normal(size=64);fn=raw-np.dot(raw,unit)*unit;fn/=np.linalg.norm(fn)
  g=arr(raw);d=arr(vr)-arr(vl);m=g-d*(g@d)/(d@d);R=(d@d)/(m@m)
  w=Q(patch['t_right'])-Q(patch['t_left']);tc=(Q(patch['t_right'])+Q(patch['t_left']))/2;c=arr(vl)+tc*d
  for key,v in [('c',c),('d',d),('m',m),('raw_gaussian',g),('rare_start',arr(vl)),('common_start',arr(vr))]:assert all(v==arr(s[key]))
  rl,rh=map(Q,[s['sqrt_lower'],s['sqrt_upper']]);assert 0<rl and rl**2<=R<rh**2 and rh-rl<=Q(1,2**80) and Q(s['ratio'])==R
  intercept=(q-c[axis])/(w*d[axis]);slope=-m[axis]/d[axis];v0=c+w*d*intercept; dv=w*(m+d*slope)
  low=[];high=[]
  for l,h,cc,dd in [(-8,8,intercept,slope),(0,1,tc+w*intercept,w*slope),*((l,h,v0[j],dv[j]) for j,(l,h) in enumerate(clipped) if j!=axis)]:
   if dd: vals=sorted([(l-cc)/dd,(h-cc)/dd]);low.append(vals[0]);high.append(vals[1])
   else:assert l<cc<h
  lo,hi=max(low),min(high);assert lo==Q(s['rational_lower'])<0<Q(s['rational_upper'])==hi
  assert max(lo,-4*rl)==Q(s['inner_rational_lower']) and min(hi,4*rl)==Q(s['inner_rational_upper'])
  coefferr=max(abs(Q(float(w)*norm)*Q(n)-w*mm*r) for n,mm in zip(fn,m) for r in (rl,rh))
  err=max(abs(Q(x)-y) for x,y in zip(fd,d))+4*coefferr+Q(5,2**48)
  assert err<=Q(s['grid_uniform_error_bound'])
  def val(v,j):return c[j]+w*(v[0]*d[j]+v[1]*m[j])
  for nm,rt in [('inner',rl),('outer',rh)]:
   vs=[(Q(x),y) for x,y in product([-8,8],[-4*rt,4*rt])]
   assert set(vs)==set(vertices(u[nm+'_domain_vertices']))
   assert all(0<=tc+w*x<=1 for x,y in vs) and all(abs(val(v,j))<=1 for v in vs for j in range(64))
   for side,hf in enumerate(u['halves']):
    sign=1 if side else -1; sideid=B if side else A;assert hf['point_id']==sideid
    sel={v for v in vs if sign*(val(v,axis)-q)>=0}
    assert any(sign*(val(v,axis)-q)>0 for v in sel)
    for v,y in combinations(vs,2):
     if v[0]!=y[0] and v[1]!=y[1]:continue
     h1,h2=val(v,axis)-q,val(y,axis)-q
     if h1*h2<0:sel.add(tuple(V+h1/(h1-h2)*(Y-V) for V,Y in zip(v,y)))
    ordered=vertices(hf[nm+'_vertices']);assert len(sel)==len(ordered) and sel==set(ordered)
    if nm=='inner':
     area=abs(sum(x*ordered[(j+1)%len(ordered)][1]-y*ordered[(j+1)%len(ordered)][0] for j,(x,y) in enumerate(ordered)))/2
     assert area==Q(hf['inner_area'])>0;continue
    assert len(hf['extrema'])==128 and {(r['axis'],r['end']) for r in hf['extrema']}=={(j,e) for j in range(64) for e in ('lo','hi')}
    for rec in hf['extrema']:
     j=rec['axis'];lower=rec['end']=='lo';l,h,closed=(b if side else a)[j];strict=lower or not closed
     vals=[l-val(v,j) if lower else val(v,j)-h for v in ordered];eq=[ii for ii,zv in enumerate(vals) if zv==0]
     assert max(vals)==Q(rec['max_violation'])<=0 and strict==rec['strict'] and eq==rec['equality_vertices'] and (not eq or not strict or (side and all(val(ordered[ii],axis)==q for ii in eq)))
     ext+=1
  ids=[j for j in range((idx-1)*1625,idx*1625) if int(ledger[j]['direction_index']) in (0,di)]
  grid=pts[ids]; member=[]
  for bb in (a,b):
   member.append(np.logical_and.reduce([(grid[:,j]>floorfloat(l)) & ((grid[:,j]<=floorfloat(h)) if closed else (grid[:,j]<ceilfloat(h))) for j,(l,h,closed) in enumerate(bb)]))
  assert np.all(member[0]^member[1])
  for pos,j in enumerate(ids):
   row=ledger[j];xi=Q(row['xi']);ss=Q(row['s']);tf=float(tc)+float(xi)*float(w);assert Q(tf)==tc+xi*w
   xx=vl+tf*fd
   if ss:xx+=float(ss)*(float(w)*norm)*fn
   assert xx.tobytes()==pts[j].tobytes()
   h=c[axis]+w*xi*d[axis]-q;y=w*ss*m[axis]
   def sg(v):return int(v>0)-int(v<0)
   sign=sg(h) if not y else sg(y) if not h or sg(h)==sg(y) else sg(h)*sg(h*h-y*y*R)
   predicted=A if member[0][pos] else B
   assert predicted==(B if sign>0 else A) and reg[predicted]['label']==row['orbit_id']==hist[j]['certified_label'] and int(hist[j]['P1_witness_point_id'])==predicted and int(hist[j]['ideal_wall_sign'])==sign
   seen.add(j)
assert len(seen)==45500 and ext==14336
write('06-RGEO-INDEPENDENT-RESULTS.json',dict(faces=28,sections=56,halves=112,extrema=ext,bitwise_points_and_labels=len(seen),verified='face relative interiors and cubes, exact section intervals, error enclosure, domains, strict facets and membership'))
