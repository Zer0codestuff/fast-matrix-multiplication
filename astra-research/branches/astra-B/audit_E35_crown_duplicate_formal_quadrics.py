"""Generate universal duplicate-label Koszul annihilator quadrics symbolically in λ+1."""
from pathlib import Path
from itertools import combinations,combinations_with_replacement,product
from flint import nmod_mat
import numpy as np
import sys,time,json
p0=65521
def sig(g):return (-1)**sum(a>b for i,a in enumerate(g)for b in g[i+1:])
def kernel(l):
    return [[-l,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,l,1,0,0,1,0,0,0,0,0],[-l,l-1,l,0,-1,0,0,-1,0,0,-l,0,1,0,0,1,0,0,0,0],[l*l,-l*(l-2),-l*(l-1),0,l,0,0,l-1,0,0,0,-l,-l,0,0,0,0,1,0,0]]
def run(l,w):
    n=2*l;Q=list(combinations_with_replacement(range(n),2));ij={a:i for i,a in enumerate(Q)};K=kernel(l+w);A=list(combinations(range(5),2));aa=list(combinations(range(4),2));c=0;tt=time.monotonic();R=[]
    for i,j in combinations(range(l),2):
        X=[{i:1},{l+i:1},{q:2 if q==i else 1 for q in range(l)if q!=j},{l+q:2 if q==i else 1 for q in range(l)if q!=j}]
        T0=[[1,0]if r==i else ([0,1]if r==l+i else [0,0])for r in range(n)]
        I=[(i,j),(i+l,j+l)]
        J=[r if r!=j else i for r in range(n)];J[j+l]=i+l
        for H in K:
            W={}
            for b0 in (0,1):
                for z in range(10):
                    c0=H[b0*10+z];a,b=A[z]
                    if not c0 or b>=4:continue
                    for r,t in X[a].items():
                        for s,u in X[b].items():
                            if r==s:continue
                            for q,v in enumerate(J):
                                if v in (r,s):continue
                                v0=(r,s,v);j0=tuple(sorted(v0));w0=sig(v0)*c0*t*u
                                Y=W.setdefault(j0,{})
                                for f,d in zip(I[b0],(1,-1),strict=True):
                                    k0=ij[tuple(sorted((f,q)))];Y[k0]=Y.get(k0,0)+w0*d
            for z in W.values():
                if any(z.values()):
                    F=[0]*len(Q)
                    for k0,v in z.items():F[k0]=v%p0
                    R.append(F)
        if len(R)>len(Q)*2:
            M,k0=nmod_mat(R,p0).rref();R=[[int(M[i,j])for j in range(len(Q))]for i in range(k0)]
    M,k0=nmod_mat(R,p0).rref();Q0=np.asarray(M.tolist(),dtype=np.int64)[:k0]
    B=list(combinations_with_replacement(range(n),3));P={u:i for i,u in enumerate(B)}
    R0=np.zeros((len(Q0)*n,len(B)),dtype=np.int64)
    for k0 in range(n):
        co=[P[tuple(sorted((*u,k0)))]for u in Q];R0[k0*len(Q0):(k0+1)*len(Q0),co]=Q0
    S=nmod_mat(R0.tolist(),p0).rank()
    print(l,w,'duplicate quad dim',len(Q0),'hilbert',len(B)-S,time.monotonic()-tt,flush=True)
    Path(f'B-E35-CROWN{l}-WEIGHT{w}-DUPLICATE-QUADRICS.json').write_text(json.dumps(dict(l=l,weight=w,p=p0,quadratic_dim=len(Q0),cubic_dim=len(B)-S,quadrics=Q0.tolist()),separators=(',',':'))+chr(10))
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
