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
@lru_cache(None)
def model(seed,ix):
 d=file('BANKS.npz').parent.parent/f'S{seed}'
 with np.load(d/'STATE-100000.npz',allow_pickle=False) as s,np.load(d/'BANKS.npz',allow_pickle=False) as b:
  rows=read(data/'models/TEST-INDEX-MAPPING.json')['rows']; hits=[v for v in rows if v['seed']==seed and v['test_index']==ix];assert len(hits)==1; row=hits[0]; x=b['test_x'][row['stored_row']];assert hashlib.sha256(x.tobytes()).hexdigest()==row['raw_sha256'];F=s['F'];G=s['G'];C=s['C'];th=s['theta']
  u=np.array([sum(Q(v)*int(k) for v,k in zip(row,x))/32-Q(t) for row,t in zip(F,th)],object)
  W=np.array([[Q(a)*Q(b) for a,b in zip(ra,rb)] for ra,rb in zip(G,C)],object)
  D=max(v.denominator for v in [*u,*W.flat])
  return D,np.array([int(v*D) for v in u],object),np.vectorize(lambda v:int(v*D),otypes=[object])(W),F@x/32-th,G*C
@lru_cache(None)
def offset(seed,ix,s):
 D,U,W,_,_=model(seed,ix);mask=np.unpackbits(np.frombuffer(bytes.fromhex(s),np.uint8)).astype(bool)
 return U-W[:,mask].sum(axis=1)
plans=lines(z1,'30-PERT*'); mr=lines(z1,'31-MR*'); mf=lines(z1,'32-MF*'); mf0=lines(z0,'04-MF*')
cohort=read(z0/'cohort.json')['records'];assert len(cohort)==126 and {int(v['point_id']) for v in cohort}==set(reg)==set(wit)
for v in cohort:
 i=int(v['point_id']);assert all(v[k]==vv for k,vv in ledger[i].items())
from collections import defaultdict
groups=defaultdict(list);results=[];pert=[];allstarts=set()
for rec,fr,plan in [*( (wit[f['point_id']],f,None) for f in mf0),*zip(mr,mf,plans)]:
 i=rec['point_id'];r=reg[i];l=ledger[i]; assert int(l['point_id'])==i and r['label']==l['orbit_id']
 seed,ix=int(l['seed']),int(l['test_index']);D,U,W,uf,wf=model(seed,ix)
 orig=pts[i].copy();x=orig.copy();w=wit[i];J=r['J']
 if plan:
  assert (i,rec['perturbation_index'])==(plan['point_id'],plan['perturbation_index'])==(fr['point_id'],fr['perturbation_index'])
  k=plan['axis']; assert k==min(a[0] for a in r['active'])
  target=Q(x[k])+plan['sign']*Q(plan['scale'])*Q(r['R_U1'])
  x[k]=float(target);diff=Q(x[k])-Q(orig[k]);assert x[k].hex()==plan['start_value'] and 0<abs(diff)<Q(r['r_star']) and abs(x[k])<=1 and x.tobytes() not in allstarts
  allstarts.add(x.tobytes())
 d=max(D,max(Q(v).denominator for v in x)); N=np.array([int(Q(v)*d) for v in x],object); den=d
 cyc=np.array(w['cycle']['num'],object);q=w['cycle']['den'];p=len(cyc);mn=min(abs(v) for v in cyc.flat); m=Q(mn,q);word=w['word']
 assert p==len(word) and all(word!=word[h:]+word[:h] for h in range(1,p)) and m==Q(*w['exact_min_margin'])>0
 assert hashlib.sha256(min('|'.join(word[h:]+word[:h]) for h in range(p)).encode()).hexdigest()==l['orbit_id']==fr['orbit_id']==rec['orbit_id']
 for j,c in enumerate(cyc):
  assert bits(c>0)==word[j] and np.all(10*D*cyc[(j+1)%p]==7*D*c+3*q*offset(seed,ix,word[j]))
 first=None; lowers=[[] for _ in x];uppers=[[] for _ in x]
 for t in range(257):
  sym=bits(N>0);assert sym==rec['symbols'][t] and not np.any(N==0) and not rec['zero_masks']
  ph=(t-161)%p; distance=max(abs(N*q-den*cyc[ph]))
  if first is None and distance<den*mn:first=t
  if t==J:assert distance<den*mn
  if not plan and t<=J:
   for k in range(64):
    if t<J:
     a=Q(-N[k],d*7**t); (lowers if N[k]>0 else uppers)[k].append((a,t,'PREFIX_POS_STRICT' if N[k]>0 else 'PREFIX_NONPOS_CLOSED'))
    else:
     for sign,bounds,kind in [(-1,lowers,'TERMINAL_LOWER_STRICT'),(1,uppers,'TERMINAL_UPPER_STRICT')]:
      bounds[k].append((Q(den*(cyc[ph,k]+sign*mn)-q*N[k],q*d*7**t),'J',kind))
  if t<256:N=7*N+3*(den//D)*offset(seed,ix,sym);den*=10
 assert rec['symbols'][161:]==[word[j%p] for j in range(96)]
 if plan:
  assert first==rec['earliest_entry_t'];pert.append([i,plan['perturbation_index'],first])
 else:
  assert first==J==w['witness']['t'];dist=[];active=[]
  for k,e in enumerate(r['endpoints']):
   for side,ls,fn in [('lo',lowers[k],max),('hi',uppers[k],min)]:
    value=fn(a for a,t,s in ls);acts=[[t,s] for a,t,s in ls if a==value]
    assert value==Q(e[side]) and sorted(map(str,acts))==sorted(map(str,e[side+'_act']))
    if side=='hi':assert e['hi_closed']==all(s=='PREFIX_NONPOS_CLOSED' for t,s in acts)
    dist.append(abs(value));active.extend((abs(value),[k,t,s]) for t,s in acts)
  rad=min(dist);assert rad==Q(r['r_star']) and sorted(str(a) for h,a in active if h==rad)==sorted(map(str,r['active'])) and min(rad,1-max(Q(abs(v)) for v in x))==Q(r['R_U1'])
  results.append([i,J,str(m)])
 key=(seed,ix,i if plan else len(results)-1-fr['batch_offset'],plan['perturbation_index'] if plan else -1)
 groups[key].append((x,fr))
for (s,ix,_,_),pairs in groups.items():
 v=np.stack([v for v,f in pairs]);D,U,W,u,w=model(s,ix)
 assert len(v)==pairs[0][1]['batch_size']
 for t in range(257):
  h=v>0;assert not (v==0).any()
  for row,(_,f) in zip(h,pairs):assert bits(row)==f['symbols'][t] and not f['zero_masks']
  if t<256:v=.7*v+.3*(u-h.astype(float)@w.T)
comp=0
boxes={i:box(i) for i in reg}
for a,b in combinations(reg,2):
 if any(reg[a][k]!=reg[b][k] for k in ('seed','test_index')) or reg[a]['label']==reg[b]['label']:continue
 comp+=1;assert any(max(l,L)>=min(h,H) for (l,h,_),(L,H,_) in zip(boxes[a],boxes[b]))
assert (len(results),len(pert),comp)==(126,504,743)
write('04-A7-P0-INDEPENDENT-RESULTS.json',dict(rows_point_J_margin=results,mf_verified=len(results),horizon=256))
write('05-A7-P1-INDEPENDENT-RESULTS.json',dict(regions=len(results),perturbations_point_index_first_entry=pert,disjoint_pairs=comp,mf_verified=len(pert)))
