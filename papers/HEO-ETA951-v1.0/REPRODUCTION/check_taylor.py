"""A3 Taylor checker adapted to this recorded-evidence bundle."""
from pathlib import Path
import json,sys,hashlib,time
from fractions import Fraction as F
O = Path(__file__).resolve().parent / 'certificates'
if not __debug__ or sys.flags.optimize:raise RuntimeError("assertions disabled")
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rd=lambda p:json.loads(p.read_bytes())
def need(x,msg):
 if not x:raise ValueError(msg)
def dy(x):
 m,e=x;return F(int(m))*F(2)**e
def iv(x):
 m,r=map(dy,x);need(r>=0,"radius");return (m-r,m+r)
def pair(a):return tuple(map(F,a))
def incl(a,b):return b[0]<=a[0]<=a[1]<=b[1]
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):
 z=[x*y for x in a for y in b];return min(z),max(z)
def flat(x):return [z for r in x for z in r]
def assembly(c,h,rem):
 need(len(c)==17,"degree")
 a=c[-1]
 for b in reversed(c[:-1]):a=plus(mul(a,h),b)
 need(h[0]>0,"step sign")
 return plus(a,mul(rem,(h[0]**17,h[1]**17)))
def norm(a):
 a=dict(a);a.pop("elapsed_s",None);return a
def check(stage):
 t=time.monotonic()
 steps,dim={"P1":(3072,1),"P3":(128,56)}[stage]
 new=rd(O/(stage+".json"))
 logs=O/(stage+".json.taylor.jsonl")
 records=new["step_records"] if stage=="P1" else new["all_steps"]
 need(len(records)==steps,"source record count")
 qlo,qhi=F(49033427341,3355443200000),F(24516713671,1677721600000)
 counts={"steps":0,"components":0,"coefficients":0,"remainders":0,"horner_inclusions":0,"picard_inclusions":0,"initial_links":0,"export_inclusions":0,"clock_positive":0}
 failures=[];total_fail=0;prev=None
 def mark(cond,kind,i,j=None):
  nonlocal total_fail
  if cond:counts[kind]+=1
  else:
   total_fail+=1
   if len(failures)<30:failures.append(dict(kind=kind,step=i,component=j))
 with logs.open("r",encoding="utf8")as f:
  for i,line in enumerate(f):
   need(i<steps,"too many records")
   v=json.loads(line);r=records[i];need(v["index"]==i,"index")
   h=iv(v["h"]);need(h[0]>0,"step")
   if stage=="P1":
    need(r["cell"]==i%1024 and pair(r["phase_factor"])==(F(i%1024,1024),F(i%1024+1,1024)),"phase")
    initial=[v["initial"]];cs=[v["c"]];rem=[v["remainder"]];end=[v["end"]];tube=[v["tube"]];pic=[v["picard"]];export=[r["q_end"]];tube_export=[r["q_tube"]];clock_export=r["D"]
    if i%1024==0:
     expected=[(qlo,qlo),(qhi,qhi),(qlo,qhi)][i//1024]
     mark(incl(expected,iv(initial[0])),"initial_links",i,0)
    else:mark(initial==prev,"initial_links",i,0)
   else:
    need(v["sub"]==1 and v["h"]==v["s"] and r["step"]==i and pair(r["phase_factor"])==(F(i,128),F(i+1,128)),"phase")
    initial=v["initial"];cs=v["c"];rem=v["remainder"];end=v["end"];tube=v["tube"];pic=v["picard"];export=r["z_end"]+flat(r["J_end"]);tube_export=r["z_tube"]+flat(r["J_tube"]);clock_export=r["Fy"]
    expected=[(F(0),F(0)),(F(1),F(1)),(qlo,qhi),(F(1),F(1)),(qlo,qhi),(qlo,qhi),(qlo,qhi)]+[(F(a==b),F(a==b))for a in range(7)for b in range(7)]
    if i==0:
     for j in range(dim):mark(incl(expected[j],iv(initial[j])),"initial_links",i,j)
    else:
     for j in range(dim):mark(initial[j]==prev[j],"initial_links",i,j)
   need(all(len(x)==dim for x in [initial,cs,rem,end,tube,pic,export,tube_export]),"dimension")
   clock=iv(v["clock"]);mark(clock[0]>0 and incl(clock,pair(clock_export)),"clock_positive",i)
   for j in range(dim):
    x=iv(initial[j]);b=iv(tube[j]);p=iv(pic[j]);y=iv(end[j]);c=list(map(iv,cs[j]));rr=iv(rem[j])
    need(len(c)==17 and cs[j][0]==initial[j],"initial coefficient")
    mark(incl(x,b) and incl(p,b),"picard_inclusions",i,j)
    mark(incl(y,pair(export[j])) and incl(b,pair(tube_export[j])),"export_inclusions",i,j)
    z=assembly(c,h,rr);mark(incl(z,y),"horner_inclusions",i,j)
    counts["components"]+=1;counts["coefficients"]+=17;counts["remainders"]+=1
   prev=end;counts["steps"]+=1
 need(counts["steps"]==steps,"missing evidence")
 if stage=="P1":
  need(new["bracket_ok"] and F(new["endpoints"]["QLO"]["F_upper"])<0<F(new["endpoints"]["QHI"]["F_lower"]),"bracket")
 else:
  K=new["K"];need(K==[1,1,-1,1,-1,-1,-1],"K")
  for i,row in enumerate(new["J_unsigned_exact"]):
   for j,z in enumerate(row):
    x=pair(z);need(pair(new["DS0_exact"][i][j])==(x if K[i]==1 else (-x[1],-x[0])),"twist")
 return dict(stage=stage,status="PASS" if total_fail==0 else "PARTIAL_WITH_EXPLICIT_RESIDUALS",result_sha256=sha(O/(stage+".json")),evidence_sha256=sha(logs),evidence_bytes=logs.stat().st_size,counts=counts,failures_total=total_fail,failures_sample=failures,wall_s=time.monotonic()-t,scope="exact dyadic midpoint-radius interval assembly from recorded coefficient and remainder balls; no independent generation of coefficients, no library soundness proof. Picard tests stored image, not independent image evaluation.")

if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in ("P1", "P3"):
        raise SystemExit("usage: python -I -B check_taylor.py P1|P3")
    result = check(sys.argv[1])
    print(json.dumps(result), flush=True)
    if result["status"] != "PASS":
        raise SystemExit(1)
