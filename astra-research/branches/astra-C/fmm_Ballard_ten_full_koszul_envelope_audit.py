"""Independent exact audit of full Koszul envelope clique certificates (integers/rationals in FLINT)."""
from pathlib import Path
from itertools import combinations, product, combinations_with_replacement
import argparse,json
from flint import fmpz_mat, fmpq_mat
from fmm_ballard_standard_cyclic_two_fixed import seed
P=argparse.ArgumentParser();P.add_argument('--source',required=True);P.add_argument('--out',required=True);P.add_argument('--max-per-case',type=int,default=5);a=P.parse_args()
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
 for w in range(3):
  for v in uu:terms.append([v[(j-w)%3].tolist() for j in range(3)])

def cols(A,n):return fmpz_mat([[A[i,j] for j in n] for i in range(A.nrows())])
def pp(M):
 A,d,r=M.rref();return [next(j for j in range(A.ncols()) if A[i,j]) for i in range(r)]

def rebuild(z):
 m=z['mode'];d,b,c=z['dims'];p=z['p'];ix=z['ids'];coord=z['coordinates'] if 'coordinates' in z else [z['coords'][(j+m)%3] for j in range(3)]
 A,B,C=[[[int(terms[i][(j+m)%3][u]) for i in ix] for u in co] for j,co in enumerate(coord)]
 if 'projector' in z:A=[[sum(a*A[k][i] for k,a in enumerate(j)) for i in range(len(ix))] for j in z['projector']]
 if 'projectors' in z:A,B,C=[[[sum(a*V[k][i] for k,a in enumerate(j)) for i in range(len(ix))] for j in SS] for SS,V in zip(z['projectors'],[A,B,C])]
 assert (len(A),len(B),len(C))==(d,b,c)
 T=[[[sum(x*y*z for x,y,z in zip(A[i],B[j],C[k])) for k in range(c)] for j in range(b)] for i in range(d)]
 I=list(combinations(range(d),p));J={v:i for i,v in enumerate(combinations(range(d),p+1))};rr=[];M=[[0]*(len(I)*b) for _ in range(len(J)*c)]
 for i,v in enumerate(I):
  for k in range(d):
   if k in v:continue
   j=J[tuple(sorted((*v,k)))];sg=(-1)**sum(u<k for u in v);rr.append((i,j,k,sg))
   for s,t in product(range(c),range(b)):M[j*c+s][i*b+t]=sg*T[k][t][s]
 return (A,B,C),T,fmpz_mat(M),rr,len(I),len(J)

def compute(z,W,T,F,D,ni,nj,flip):
 A,B,C=W;d,b,c=map(len,W)
 if flip:
    F=F.transpose();D=[(j,i,l,s) for i,j,l,s in D];ni,nj=nj,ni;b,c=c,b;B,C=C,B;T=[list(zip(*s)) for s in T]
 R,n=F.transpose().nullspace();N=cols(R,range(n)).transpose();del R
 if n==0:return dict(side='R' if flip else 'L',proof=False,note='full image')
 Erows=[[0]*(d*c) for _ in range(ni*n)]
 for i,j,l,s in D:
  for v in range(n):
   for u in range(c):Erows[i*n+v][l*c+u]=s*int(N[v,j*c+u])
 E=fmpz_mat(Erows);R,k=E.nullspace();K=cols(R,range(k));del R
 raw=fmpz_mat([[A[i][t]*C[j][t] for t in range(len(A[0]))] for i,j in product(range(d),range(c))]);test=E*raw
 valid=[k0 for k0 in range(raw.ncols()) if all(not test[j,k0] for j in range(test.nrows()))]
 V0=fmpz_mat([[raw[i,j] for j in valid]+[K[i,j] for j in range(k)] for i in range(d*c)]);V=cols(V0,pp(V0));assert V.ncols()==k
 if not k:return dict(side='R' if flip else 'L',proof=True,why='empty envelope',rank_env=0)
 if k>34:return dict(side='R' if flip else 'L',proof=False,why='deferred large envelope',rank_env=k)
 I=list(combinations_with_replacement(range(k),2));Z=[[int(V[i,j]) for j in range(k)] for i in range(d*c)];R=[]
 for (i,j),(u,v) in product(combinations(range(d),2),combinations(range(c),2)):
  x,y,t,s=Z[i*c+u],Z[j*c+v],Z[i*c+v],Z[j*c+u]
  q=[x[h]*y[l]-t[h]*s[l]+(x[l]*y[h]-t[l]*s[h] if h!=l else 0) for h,l in I]
  if any(q):R.append(q)
 if R:
  R,den,rnk=fmpz_mat(R).rref();unit=[]
  for h in range(rnk):
   nz=[j for j in range(len(I)) if R[h,j]]
   if len(nz)==1:unit.append(nz[0])
 else:rnk=0;unit=[]
 us=set(unit);dead={i for j,(i,l) in enumerate(I) if i==l and j in us};act=set(range(k))-dead
 edges={i:{j for j in act if j!=i and I.index((min(i,j),max(i,j))) not in us} for i in act};grp=[]
 while act:
  vis={min(act)};todo=list(vis)
  while todo:
   i=todo.pop()
   for j in edges[i]-vis:vis.add(j);todo.append(j)
  grp.append(sorted(vis));act-=vis
 D0=fmpz_mat([[T[i][j][l] for j in range(b)] for i,l in product(range(d),range(c))]);sel=pp(V.transpose());assert len(sel)==k
 Vq=fmpq_mat([[V[i,j] for j in range(k)] for i in sel]);C0=Vq.inv()*fmpq_mat([[D0[i,j] for j in range(b)] for i in sel]);assert fmpq_mat(V)*C0==fmpq_mat(D0)
 qdead=any(C0[i,j] for i in dead for j in range(b));ranks=[fmpq_mat([[C0[i,j] for j in range(b)] for i in G]).rank() for G in grp]
 return dict(side='R' if flip else 'L',rank_env=k,original_in_env=valid,degree2_rank=rnk,units=[I[i] for i in unit],dead=sorted(dead),groups=list(zip(grp,ranks)),proof=qdead or sum(ranks)>z.get('goal',9),ranksum=sum(ranks),used_dead=bool(qdead))
O={}
for ix,rr in json.loads(Path(a.source).read_text()).items():
 q0=[]
 for z in [v for v in rr if v['proof']][:a.max_per_case]:
  W,T,F,D,ni,nj=rebuild(z);r=F.rank();t=z['target'];out=dict(case=int(ix),ids=z['ids'],mode=z['mode'],coords=z['coords'],p=z['p'],dims=z['dims'],rank=r,target=t)
  if 'projector'in z:out['projector']=z['projector']
  if 'projectors'in z:out['projectors']=z['projectors']
  if 'goal'in z:out['goal']=z['goal']
  if r>t:
     out.update(proof=True,type='koszul')
  elif r>=t-1:
     Z=[compute(z,W,T,F,D,ni,nj,flip) for flip in (False,True)];out.update(proof=(any if r==t else all)(s['proof'] for s in Z),type='exterior envelope',envelopes=Z)
  else:raise AssertionError((ix,r,t))
  q0.append(out);print(ix,r,t,out['proof'],[(v.get('rank_env'),v.get('ranksum'),v['proof']) for v in out.get('envelopes',[])],flush=True)
  O[ix]=q0;Path(a.out).write_text(json.dumps(O,indent=2));
  if out['proof']:break
