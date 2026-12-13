"""A2 central arithmetic checks adapted to stored evidence."""
from pathlib import Path
from fractions import Fraction as F
import json, sys
if not __debug__ or sys.flags.optimize:
    raise RuntimeError("assertions disabled")

DATA = Path(__file__).resolve().parent / "certificates"
read = lambda path: json.loads(path.read_bytes())
r = read(DATA / "P1.json")
t = read(DATA / "P2-TUBE.json")
c = read(DATA / "P3.json")
m = read(DATA / "P4-METRIC.json")
ql,qh=F(49033427341,3355443200000),F(24516713671,1677721600000)
assert r["bracket_ok"] and F(r["endpoints"]["QLO"]["q0"])==ql and F(r["endpoints"]["QHI"]["q0"])==qh and F(r["endpoints"]["QLO"]["F_upper"])<0<F(r["endpoints"]["QHI"]["F_lower"])
assert len(r["step_records"])==3072 and len(r["cell_tubes_exact"])==1024
for i,x in enumerate(r["step_records"]):
 k=i%1024;assert x["cell"]==k and list(map(F,x["phase_factor"]))==[F(k,1024),F(k+1,1024)] and F(x["D"][0])>0
 if i>=2048:assert list(map(F,x["q_tube"]))==list(map(F,r["cell_tubes_exact"][k]))
assert t["ALL_PASS"] and t["bisections"]==0 and len(t["exact_cells"])==1024
for k,x in enumerate(t["exact_cells"]):
 assert x["cell"]==k and list(map(F,x["q_range"]))==list(map(F,r["cell_tubes_exact"][k]))
 z={n:F(v)for n,v in x["bounds"].items()}
 assert z["fy_lo"]>F(1,10) and z["fy_hi"]<3 and z["rowJ"]<=7 and z["rowH"]<=72 and z["rowFy"]<3
for n,v in t["exact_aggregate"].items():assert F(v)==(min if n=="fy_lo" else max)(F(x["bounds"][n])for x in t["exact_cells"])
I=range(7)
def sub(a,b):
 l,u=map(F,a);L,U=map(F,b);return L<=l<=u<=U
assert list(map(F,c["q_src"]))==[ql,qh] and c["K"]==[1,1,-1,1,-1,-1,-1] and c["N"]==128 and len(c["all_steps"])==128
for k,x in enumerate(c["all_steps"]):
 assert x["step"]==k and list(map(F,x["phase_factor"]))==[F(k,128),F(k+1,128)] and F(x["Fy"][0])>0
 assert all(sub(x["picard_z_image"][i],x["z_tube"][i])for i in I)
 assert all(sub(x["picard_J_image"][i][j],x["J_tube"][i][j])for i in I for j in I)
 for a in x["z_remainder_coefficient"]+x["z_end"]+[v for a in x["J_remainder_coefficient"]+x["J_end"] for v in a]:assert F(a[0])<=F(a[1])
for i in I:
 for j in I:
  x=list(map(F,c["J_unsigned_exact"][i][j]));assert x==list(map(F,c["all_steps"][-1]["J_end"][i][j]))
  assert list(map(F,c["DS0_exact"][i][j]))==(x if c["K"][i]==1 else [-x[1],-x[0]])
G = [list(map(F, row)) for row in m["G"]]
g = read(DATA / "original-G.json")
assert G == [[F(v,int(g["G_scale"]))for v in row]for row in g["G_integer_numerators"]]
signed=[[list(map(F,a))for a in row]for row in c["DS0_exact"]];A=[[(lo+hi)/2 for lo,hi in row]for row in signed];R=[[(hi-lo)/2 for lo,hi in row]for row in signed]
assert A==[list(map(F,row))for row in m["center"]] and R==[list(map(F,row))for row in m["radii"]]
def pivots(a):
 a=[row[:]for row in a];assert all(a[i][j]==a[j][i]for i in I for j in I)
 p=[]
 for k in I:
  z=a[k][k];assert z>0;p.append(z)
  for i in range(k+1,7):
   for j in range(k+1,7):a[i][j]-=a[i][k]*a[k][j]/z
 return p
def norm(a):return max(sum(abs(v)for v in row)for row in a)
def mm(a,b):return [[sum(a[i][k]*b[k][j]for k in I)for j in I]for i in I]
assert pivots([[G[i][j]-F(i==j)for j in I]for i in I])==list(map(F,m["G_minus_I_LDL"]))
assert norm(G)==F(m["G_norm_inf"]) and 7*norm(G)<64
v=mm(mm(list(map(list,zip(*A))),G),A);g0=F(m["gamma0"])
assert pivots([[g0*g0*G[i][j]-v[i][j]for j in I]for i in I])==list(map(F,m["central_loewner_LDL"]))
err=8*norm(R);assert err==F(m["error_G_bound"]) and g0+err==F(m["gamma0_plus_error"])<=F(m["central_target"])
assert F(m["central_target"])+F(m["local_d"])==F(m["gamma_plus_d"])<F(951,1000)

print(json.dumps({
    "status": "PASS", "root_records": 3072, "tube_cells": 1024, "central_steps": 128,
    "picard_state": 896, "picard_matrix": 6272, "signed_entries": 49,
    "metric_LDL": 7, "loewner_LDL": 7,
    "scope": "stored root, tube, metric and signed records; no midpoint or backend diagnostic replay"
}))
