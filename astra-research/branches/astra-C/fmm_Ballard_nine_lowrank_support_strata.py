"""Stratify low-rank slice locus by the nine original coefficient supports."""
from pathlib import Path
from itertools import product,combinations,permutations
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse,json,math,numpy as np
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--source',default='C-FMM-340-Ballard-nine-verified-coverage.json')
P.add_argument('--max-minor',type=int,default=3);P.add_argument('--only',type=int);a=P.parse_args()
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
 for w in range(3):
  for v in uu:terms.append([v[(j-w)%3].tolist() for j in range(3)])
terms=np.asarray(terms,dtype=np.int64);p=65521
MS=[tuple(i for i in range(9) if s>>i&1) for s in range(512)]
def rref(A,red=False):
    B=np.asarray(A,dtype=np.int64).copy()%p;rp=np.arange(len(B));n=0;rows=[]
    for j in range(B.shape[1]):
        q=np.flatnonzero(B[n:,j])
        if not len(q):continue
        i=n+q[0]
        if i!=n:B[[i,n],:]=B[[n,i],:];rp[[i,n]]=rp[[n,i]]
        B[n,:]=B[n,:]*pow(int(B[n,j]),-1,p)%p
        z=0 if red else n+1
        g=B[z:,j].copy()
        if red:g[n]=0
        B[z:,j:]=(B[z:,j:]-g[:,None]*B[n,j:][None,:])%p
        rows.append((j,int(rp[n])));n+=1
        if n==len(rp):break
    return B[:n],rows
def null(A):
    B,pr=rref(A,True);js=[j for j,i in pr];kk=sorted(set(range(A.shape[1]))-set(js))
    return np.eye(A.shape[1],dtype=np.int64)[kk,:]-np.einsum('an,nj->aj',B[:,kk].T,np.eye(A.shape[1],dtype=np.int64)[js,:])
def minors(A,k,S):
    ii=np.asarray(list(combinations(range(A.shape[0]),k)));jj=np.asarray(S)
    G=np.zeros((len(ii),len(jj)),dtype=np.int64)
    for pi in permutations(range(k)):
      s=(-1)**sum(pi[i]>pi[j] for i,j in combinations(range(k),2))
      G+=s*np.prod(A[ii[:,None,:],jj[None,:,list(pi)]],axis=2)
    return G
def attempt(A,B,C,k):
    n=A.shape[0];SS=list(combinations(range(9),k))
    SM=[sum(1<<j for j in s) for s in SS]
    theta=np.einsum('ij,kj->ikj',minors(B,k,SS),minors(C,k,SS)).reshape(-1,len(SS))
    possible=[];Z=[];needed={}
    for mask in range(1,512):
       J=MS[mask]; outside=MS[511-mask]
       K=null(A[:,outside].T)
       if K.shape[0]==0 or np.any(np.all(K@A[:,J]%p==0,axis=0)):continue
       if len(rref(B[:,J])[1])+len(rref(C[:,J])[1])-len(J)>=k:continue
       cols=[i for i,t in enumerate(SM) if t&mask==t]
       if cols:
          P,Q=rref(theta[:,cols],True)
          for i,m in enumerate(P):
             nz=np.flatnonzero(m)
             if len(nz)==1:
                 needed[mask]=(cols,[u for r,u in Q],int(nz[0]));break
          else:
              possible.append(mask);Z.extend(K.tolist());continue
          continue
       possible.append(mask);Z.extend(K.tolist())
    rank_guess=len(rref(np.array(Z,dtype=np.int64).reshape(-1,n))[1])
    if rank_guess==n:return rank_guess,None
    # Certify every modularly removed support over Q independently.
    Aa,Bb,Cc=map(lambda M:Matrix(M.tolist()),(A,B,C));Z=[];certs={}
    for mask in range(1,512):
       J=MS[mask];outside=MS[511-mask]
       K=Aa[:,outside].T.nullspace()
       if not K or any(all((v.T*Aa[:,j])[0]==0 for v in K) for j in J):continue
       rb=len(rref(B[:,J])[1]);rc=len(rref(C[:,J])[1])
       if rb+rc-len(J)>=k:
           assert Bb[:,J].rank()+Cc[:,J].rank()-len(J)>=k
           certs[str(mask)]=dict(sylvester=[rb,rc]);continue
       if mask in needed:
           cols,rows,j=needed[mask];W=Matrix(theta[rows,:][:,cols].tolist()).T
           target=Matrix.eye(len(cols))[:,j]
           try:q=W.gauss_jordan_solve(target)[0]
           except ValueError:pass
           else:
              assert W*q==target
              certs[str(mask)]=dict(monomial=list(SS[cols[j]]),coefficients={r:str(v) for r,v in zip(rows,q) if v});continue
       Z.extend(K)
    cat=Matrix.hstack(*Z) if Z else Matrix.zeros(n,0);left=cat.T.nullspace()
    if left:return cat.rank(),dict(linear=[str(q) for q in left[0]],mask_certificates=certs,span_rank=cat.rank())
    return n,None
records=json.loads(Path(a.source).read_text())['survivors'];out=[]
for ix,rr in enumerate(records):
 if a.only is not None and ix!=a.only:continue
 ids=rr['ids'];goal=rr['goal'];W=[terms[ids,m,:].T for m in range(3)]
 W=[V[[j for j,k in rref(V.T)[1]],:] for V in W]
 for m in sorted(range(3),key=lambda j:-W[j].shape[0]):
    A,B,C=[W[(m+j)%3] for j in range(3)];n,b,c=A.shape[0],B.shape[0],C.shape[0]
    k=goal-n+2
    if not 2<=k<=min(a.max_minor,b,c):continue
    q,res=attempt(A,B,C,k)
    if res:
        out.append(dict(ids=ids,mode=m,minor_size=k,**res))
        Path(a.out).write_text(json.dumps(out,indent=2));break
 if (ix+1)%5==0 or (out and out[-1]['ids']==ids):
    print(ix+1,'hits',len(out),flush=True)
Path(a.out).write_text(json.dumps(out,indent=2))
