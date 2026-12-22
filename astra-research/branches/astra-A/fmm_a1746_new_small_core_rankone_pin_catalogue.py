"""Find literal exact low-width pin slices of the actual small two-plus subtotals."""
from pathlib import Path
import itertools as it,json,collections as co
import numpy as np
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
P=1009
def F(x):return x.numerator*pow(x.denominator,-1,P)%P
def pin(X,d,h):
 a,b=(h+1)%3,(h+2)%3;n,m,k=d[h],d[a],d[b]
 A=np.zeros((n,m,k),dtype=np.int64)
 D=[M(m,k)for _ in range(n)]
 for t,z in X.items():A[t[h],t[a],t[b]]=F(z);D[t[h]][t[a],t[b]]=Q(str(z))
 J=[];V=[x for x in it.product((0,1,-1),repeat=n)if any(x)and next(v for v in x if v)>0]
 for step in range(0,len(V),256):
    G=V[step:step+256];Z=(np.asarray(G)@A.reshape(n,-1)).reshape(len(G),m,k)%P
    for f,W in zip(G,Z):
       i,j=np.where(W)
       if len(i)and np.any((W*W[i[0],j[0]]-W[:,j[0],None]*W[None,i[0],:])%P):continue
       K=sum((x*M0 for x,M0 in zip(f,D)),M(m,k))
       if K.rank()!=1:continue
       j0=next((i,j)for i,j in it.product(range(m),range(k))if K[i,j])
       i,j=j0;B=[None]*3
       B[a]=[str(K[r,j])for r in range(m)];B[b]=[str(K[i,t]/K[i,j])for t in range(k)]
       J.append(dict(h=h,f=f,paired=B))
 return J
def main():
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 J=json.loads(Path('FMM-A1732-reciprocal-seed-fast-two-plus-peels-result.json').read_text())['peels']
 R=[]
 for I,Z,_ in sorted(J,key=lambda z:(len(z[0]),z[0])):
    n=len(I)
    if n not in (11,12,13):continue
    X,d=compact(tensor([S[i]for i in I]));V=[p for h in range(3)for p in pin(X,d,h)]
    print(I, 'shape',d,'pins',dict(co.Counter(z['h']for z in V)),flush=True)
    R.append(dict(I=I,d=d,pins=V,source=Z))
 with Path('FMM-A1746-new-small-core-rankone-pin-catalogue-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
