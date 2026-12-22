"""A2000. Align exact common terms to A1538, preserving the whole new
153 tape. Reduce a global-looking change to an actual physical packet."""
from pathlib import Path
import itertools as it,collections as co,json,hashlib
import z3
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1992_KW_rank153_F2_mod4_audit import inds
from fmm_a1984_KauersWood_667_restriction import verify
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,koszul
from fractions import Fraction as Q
def parity(W):
 R=z3.BoolVal(False)
 for w in W:R=z3.Xor(R,w)
 return R
def main():
 P='FMM-A1993-KW-153-fixed-support-lift-result-TERNARY-EXACT-0.json'
 U=json.load(open(P));F=[[U[w][q]for w in 'uvw']for q in range(153)]
 ix=[[[i for i,z in enumerate(v)if z]for v in t]for t in F]
 N={};variables=[]
 for q,t in enumerate(ix):
  for h,ids in enumerate(t):
   for j,i in enumerate(ids):
    if not(j==0 and h in (0,1)):N[q,h,i]=1<<len(variables);variables.append((q,h,i))
 x=[0]*46656
 for q,t in enumerate(ix):
  for a,b,c in it.product(*t):
   x[(36*a+b)*36+c]^=N.get((q,0,a),0)^N.get((q,1,b),0)^N.get((q,2,c),0)
 E={}
 for m in x:
  while m:
   i=m.bit_length()-1
   if i not in E:E[i]=m;break
   m^=E[i]
 free=sorted(set(range(len(variables)))-set(E));B=[]
 for j in free:
  s=1<<j
  for i,t in sorted(E.items()):
   if (t&s).bit_count()%2:s|=1<<i
  assert all(not(t&s).bit_count()%2 for t in x)
  B.append(s)
 S,*_=frame()
 Mask=lambda t:tuple(sum(1<<j for j,z in enumerate(w)if z%2)for w in t)
 X={Mask([[int(w.get(i,0))for i in range(36)]for w in z]):i for i,z in enumerate(S)}
 Y={Mask(t):i for i,t in enumerate(F)}
 keys=sorted(X.keys()&Y.keys())
 assert len(keys)==130
 def normalized(t):
  g=[next(v for v in w if v) for w in t];a,b=g[:2]
  assert abs(a)==abs(b)==1
  return [[z*[(a),(b),(a*b)][h]for z in w]for h,w in enumerate(t)]
 Q0={}
 for v in keys:
  i=X[v];j=Y[v]
  Z0=normalized([[int(w.get(k,0))for k in range(36)]for w in S[i]])
  assert normalized(F[j])==F[j]
  eq=[]
  for h,k in it.product(range(3),range(36)):
   x0,y0=Z0[h][k],F[j][h][k]
   assert abs(x0)==abs(y0)
   if not x0:continue
   n=N.get((j,h,k),0);w=sum(((n&b).bit_count()%2)<<j0 for j0,b in enumerate(B))
   eq.append((w,int(x0!=y0)))
  Q0[i,j]=sorted(set(eq))
 Y0=[z3.Bool('z%d'%j)for j in range(len(B))]
 atom=lambda k,v:parity([Y0[j]for j in inds(k)])==bool(v)
 G={s:z3.And(*[atom(k,v)for k,v in eq])for s,eq in Q0.items()}
 solver=z3.Solver();solver.set(timeout=7000);solver.add(*G.values());st=solver.check()
 if st==z3.sat:
  W=solver.model();matched=len(G);best=matched;complete=True
 else:
  W=None;best=-1;complete=False
  for k in range(len(G)-1,-1,-1):
   solver=z3.Solver();solver.set(timeout=2500)
   solver.add(z3.PbGe([(v,1)for v in G.values()],k))
   r=solver.check()
   if r==z3.unknown:continue
   if r==z3.sat:W=solver.model();best=k;break
  assert W is not None
 w=0
 for i,y in enumerate(Y0):
  if z3.is_true(W.eval(y,model_completion=True)):w^=B[i]
 T=[[v.copy()for v in f]for f in F]
 for k0 in inds(w):
  q,h,j=variables[k0];T[q][h][j]*=-1
 J=[(i,j)for (i,j),g in G.items()if z3.is_true(W.eval(g,model_completion=True))]
 assert len(J)>=best
 for i,j in J:assert normalized([[int(q.get(k,0))for k in range(36)]for q in S[i]])==T[j]
 Q1=[[x[0],x[1],[x[2][6*j+i]for i in range(6)for j in range(6)]]for x in T];assert verify(Q1,(6,6,6))==0
 rest=set(range(153))-{i for i,j in J};rest1=set(range(153))-{j for i,j in J}
 S0=[S[i]for i in sorted(rest)]
 F0=[[{i:Q(v)for i,v in enumerate(w)if v}for w in T[j]]for j in sorted(rest1)]
 E0=tensor(S0);E1=tensor(F0);assert E0==E1
 V,d=compact(E0);basic=max(d)
 K=[koszul(V,d,h,p)for h in range(3)for p in (1,2)if p<d[h]]
 R=dict(source=P,possible_binary_overlap=len(G),matching_exact=len(J),all_achieved=complete,moved_old=sorted(rest),moved_new=sorted(rest1),shape=d,
        lower=max([basic,*(s for s,r in K)]),matched_indices=J,core_original=[[[[i,str(z)]for i,z in sorted(w.items())]for w in f]for f in S0],
        core_new=[[[[i,str(z)]for i,z in sorted(w.items())]for w in f]for f in F0])
 print({k:v for k,v in R.items()if k not in ('core_original','core_new','matched_indices')},flush=True)
 with open('FMM-A2000-KW-A1538-aligned-localized-core-result.json','x')as file:json.dump(R,file,indent=2)
 with Path('FMM-A2000-KW-strict153-A1538-aligned.txt').open('x')as file:
  file.write('6 6 6 153\n')
  for h in range(3):
   for x in T:file.write(' '.join(map(str,x[h]))+'\n')
if __name__=='__main__':main()
