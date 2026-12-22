#!/usr/bin/env python3
"""The exact local projective moduli of each exterior point/covector palette is 2D."""
from pathlib import Path
src=Path('verify_D934_DPS48_six_palette_residual_support.py').read_text()
i=src.index(' A0=[];B0=[];Den=[]')
exec(src[:i].replace('def main():','def prepare():')+' return C,G,I0,I1,P\n')

def main():
 K,G,I0,I1,P=prepare();ans=[]
 for a in range(3):
  cols={};rows={};edges=set();reps=[[],[]]
  for i,(u,v) in enumerate(K[a]):
   x=normalized(tuple(q[0,0]for q in u));y=normalized(tuple(q[0,0]for q in v))
   if x not in cols:reps[0].append(i)
   if y not in rows:reps[1].append(i)
   cols.setdefault(x,u);rows.setdefault(y,v);edges.add((x,y))
  E=list(cols);F=list(rows);R0=list(cols.values());R1=list(rows.values())
  assert len(E)==len(F)==8
  # Each label really shares the same projective ray throughout this chart.
  rr=0
  for i,(u,v) in enumerate(K[a]):
   for ins,ref in [(u,cols[normalized(tuple(q[0,0]for q in u))]),(v,rows[normalized(tuple(q[0,0]for q in v))])]:
    for j,k in product(range(4),repeat=2):
      assert not ins[j]*ref[k]-ins[k]*ref[j]
      rr+=1
  coord=[(b,i,j)for b in range(2)for i,X in enumerate([E,F][b])for j in range(4)if j!=next(k for k in range(4)if X[k])]
  jj=[];zeros=[];exterior=[]
  for i,j in product(range(8),repeat=2):
   g=sum(R0[i]*R1[j])
   if (E[i],F[j])in edges:
    assert g[0,0];exterior.append((i,j))
   else:
    assert not g;zeros.append((i,j))
    jj.append([F[j][k]if b==0 and i==l else E[i][k]if b==1 and j==l else 0 for b,l,k in coord])
  assert len(exterior)==32 and len(zeros)==32
  A=fmpq_mat(32,48,[fmpq(x)for r in jj for x in r]);_,Jrank=A.rref();assert Jrank==31
  def jet(R,i,k,h):
   u=R[i];t=next(j for j in range(4)if u[j][0,0])
   return (u[k][h]-(u[k][0,0]/u[t][0,0])*u[t][h])/u[t][0,0]
  H=[[jet([R0,R1][b],i,k,h)for b,i,k in coord]for h in ((1,0),(0,1))]
  R=[]
  for x,y in product(range(4),repeat=2):
   L=[]
   for b,i,k in coord:
    v=[E,F][b][i];t=next(j for j in range(4)if v[j])
    r=[(v[y]if k==x else 0),(v[y]if t==x else 0)]if b==0 else [(-v[x]if k==y else 0),(-v[x]if t==y else 0)]
    L.append(r[0]-v[k]*r[1])
   R.append(L)
  U=fmpq_mat(16,48,[fmpq(x)for r in R for x in r])
  All=fmpq_mat(18,48,[fmpq(x)for r in R+H for x in r])
  _,r=U.rref();_,s=All.rref();assert r==15 and s==17 and not any((A*All.transpose()).entries())
  M,u=A.rref();piv=[next(j for j in range(48)if M[i,j])for i in range(u)]
  ans.append(dict(vertex=a,zero_pairings=32,nonzero_base_pairings=32,repeated_ray_polynomial_checks=rr,
      projective_tangent=48-Jrank,incidence_jacobian_rank=Jrank,invariant_physical_gauge_tangent=r,chart_transverse_rank=s-r,
      degree_two_gauge_free_moduli=2,zero_edges=zeros,vector_representatives=reps,jacobian_pivot_cols=piv))
 out=dict(results=ans,chart_sources=[(p,hashlib.sha256(Path(p).read_bytes()).hexdigest())for p in P],
      middle_palette_conjugator=[str(g)for g in G],middle_index_matchings=[I0,I1])
 st=json.dumps(out,indent=2)+'\n';f=Path('verify-D947-DPS48-palette-incidence-germ.json');f.write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),[(d['vertex'],d['incidence_jacobian_rank'],d['chart_transverse_rank'])for d in ans],flush=True)
if __name__=='__main__':main()
