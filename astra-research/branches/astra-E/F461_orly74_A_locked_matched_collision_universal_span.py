"""Certify matched A/C collision hyperplanes by universal original dyad spans."""
from F460_orly74_A_locked_extra_coincidences import loci,conv,chart
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from F40_cross_group_rank_substitution import cols,rows,ys,null
from flint import fmpq as Q,fmpq_mat as M
from itertools import product
import gzip,json,time,sys

def flat(a,b):return [u*v for u in a for v in b]
def dedup(A):
 U={}
 for r,x,N in A:
   H=M([*[v+[0]for v in N.transpose().tolist()],x.entries()+[1]]);X,k=H.rref();key=tuple(tuple(v)for v in X.tolist()[:k]);U.setdefault(key,(r,x,N))
 return list(U.values())
def fam(F,V,x,N):
 L=[chart(F,V,x.entries())]
 for j in range(N.ncols()):
  L.append([[sum(N[i,j]*W[g][v]for i,W in enumerate(V)if N[i,j])for v in range(len(G))]for g,G in enumerate(F)])
 return L

def run():
 t0=time.perf_counter();J=json.load(gzip.open('F458-ORLY74-A-LOCKED-EXACT-14-DIMENSIONAL-WITNESS.json.gz','rt'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=map(len,T[0]);AV,CV=conv(J['A_directions']),conv(J['C_directions']);goal=matdyad(A,C)*M(B);AL,SA=loci(A,AV);CL,SC=loci(C,CV,AL.keys());R=[];print('matched unique family counts',[(ij,len(dedup(AL[ij])),len(dedup(CL[ij])))for ij in CL],flush=True)
 for ij,L0 in CL.items():
  for ra,x,N in dedup(AL[ij]):
   A0=fam(A,AV,x,N)
   for rc,y,K in dedup(L0):
    C0=fam(C,CV,y,K);U=[];seen=set()
    for X,Y in product(A0,C0):
     for u,v in zip(X,Y,strict=True):
      if not any(u)or not any(v):continue
      w=tuple(flat(u,v));j=next(k for k,t in enumerate(w)if t);w=tuple(t/w[j]for t in w)
      if w not in seen:seen.add(w);U.append(w)
    W=M(U);ii=ys(W.transpose());V=rows(W,ii);N0=null(V);Z=N0.transpose()*goal;rank=Z.rank();cert=None
    if rank:
      ij0=next(i for i,v in enumerate(Z.tolist())if any(v));cert=[[i,str(w)]for i,w in enumerate(N0.transpose().tolist()[ij0])if w];assert cert
    R.append(dict(pair=ij,A_ratio=str(ra),C_ratio=str(rc),A_free=N.ncols(),C_free=K.ncols(),ambient_rank=len(ii),target_residue=rank,annihilator_row=cert,A_point=list(map(str,x.entries())),C_point=list(map(str,y.entries())),A_basis=[[str(w)for w in v]for v in N.tolist()],C_basis=[[str(w)for w in v]for v in K.tolist()]));print({k:v for k,v in R[-1].items()if k in ('pair','A_ratio','C_ratio','ambient_rank','target_residue')},time.perf_counter()-t0,flush=True)
    open('F461-ORLY74-A-LOCKED-MATCHED-COLLISION-UNIVERSAL-SPAN.json','w').write(json.dumps(dict(source=J['source'],records=R,scope='For finite affine loci with fixed ratios, universal span of all dyad coefficients; positive exact quotient target rank excludes all paired solves at once. Continual ratio pencils only sampled; zero residual not a compatibility guarantee.'),separators=(',',':'))+'\n')
 print('complete',len(R),sum(bool(U['target_residue'])for U in R),time.perf_counter()-t0,flush=True)
if __name__=='__main__':run()
