"""Fast exact fixed-275 Hensel test of the 39->38 local trade."""
from fmm_a162_rational_rescaling_pool import *
import math
from itertools import product
import numpy as np

def ev(T):
 return np.einsum('ri,rj,rk->ijk',*T,optimize=False)

def matrices(T):return [np.array([t[i] for t in T],dtype=np.int64) for i in range(3)]

def indices(x):
 while x:
    w=x&-x;x^=w;yield w.bit_length()-1

class Jacob:
 def __init__(self,B):
    n=len(B[0]);D=[X.shape[1] for X in B];self.n=n;self.D=D;self.off=[0,n*D[0],n*(D[0]+D[1])];R={}
    for r in range(n):
        P=[np.flatnonzero(X[r]&1).tolist() for X in B]
        for k in range(3):
            c=(k+1)%3;d=(k+2)%3;O=list(range(3));O.remove(k)
            if k==0:
                for j,l in product(P[1],P[2]):
                    for i in range(D[0]):
                        t=(i*D[1]+j)*D[2]+l;R[t]=R.get(t,0)^(1<<(self.off[0]+D[0]*r+i))
            elif k==1:
                for i,l in product(P[0],P[2]):
                    for j in range(D[1]):
                        t=(i*D[1]+j)*D[2]+l;R[t]=R.get(t,0)^(1<<(self.off[1]+D[1]*r+j))
            else:
                for i,j in product(P[0],P[1]):
                    for l in range(D[2]):
                        t=(i*D[1]+j)*D[2]+l;R[t]=R.get(t,0)^(1<<(self.off[2]+D[2]*r+l))
    G={};I=[]
    for t,x in sorted(R.items()):
        v,q=self._reduce_in(x,G)
        if v:
            h=(v&-v).bit_length()-1;G[h]=(v,q|(1<<len(I)));I.append(t)
    self.R=R;self.G=G;self.pivots=I;self.order=sorted(G,reverse=True);self.free=sorted(set(range(n*sum(D)))-set(G));self.packing= np.array(I,dtype=np.intp)
 def _reduce_in(self,v,G):
    q=0
    while v:
        h=(v&-v).bit_length()-1;r=G.get(h)
        if r is None:break
        v^=r[0];q^=r[1]
    return v,q
 def solve(self,rhs,free=0):
    assert rhs.ndim==1
    p=int.from_bytes(np.packbits(rhs[self.packing].astype(np.uint8),bitorder='little').tobytes(),'little');X=free
    for h in self.order:
        w,t=self.G[h];X|=(((w&X).bit_count()^(t&p).bit_count())&1)<<h
    return X
 def certificate(self,rowid,rhs):
    z,q=self._reduce_in(self.R.get(rowid,0),self.G);assert z==0
    I=[self.pivots[j] for j in indices(q)]+[rowid];v=0;z=0
    for i in I:v^=self.R.get(i,0);z^=int(rhs[i])
    assert v==0 and z==1
    return sorted(I)
 def adjust(self,B,k,x):
    mod=1<<(k+1);seed=[]
    for j in range(3):
        X=B[j].copy().ravel();o=self.off[j];q=(x>>o)&((1<<(X.size))-1)
        for t in indices(q):X[t]+=1<<k
        X=((X+mod//2)&(mod-1))-mod//2;seed.append(X.reshape(B[j].shape))
    return seed

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('native',type=Path);p.add_argument('trade',type=Path);p.add_argument('out',type=Path);p.add_argument('--max-power',type=int,default=16);a=p.parse_args()
 sh,T=data(a.native);Z=json.loads(a.trade.read_bytes());Q=json.loads(Path(Z['mod4_result']['path']).read_bytes());K=Z['native_frozen_source_slots'];J=Z['modified_native_slots']
 B=[np.array(Q[k][len(K):],dtype=np.int64) for k in ('u','v','w')];B=[((v+2)&3)-2 for v in B];Y=ev(matrices([T[i] for i in J]));N=Jacobian=None
 F=Jacob(B);n=F.n;R=Y-ev(B);assert np.all((R&3)==0) and n==38
 initial2=sum(np.sum(x*x) for x in B);Q0=[];k=2;win=None;proof=None
 print(dict(Jacobian_rank=len(F.G),nullity=len(F.free),rows=len(F.R),vars=n*sum(F.D),initial_norm=int(initial2)),flush=True)
 while k<a.max_power:
    rhs=((R>>k)&1).ravel();x=F.solve(rhs);C=F.adjust(B,k,x);Q=Y-ev(C)
    err=np.flatnonzero(Q.ravel()&((1<<(k+1))-1))
    w=dict(lift_from_power=k,attempted_power=k+1,particular_solution_changes=x.bit_count(),valid=not len(err),
           exact_residual_nonzero=int(np.count_nonzero(Q)),exact_residual_norm2=int(np.sum(Q*Q,dtype=np.int64)),
           integer_lift_achieved=not np.any(Q));Q0.append(w);print(w,flush=True)
    if len(err):
        e=int(err[0]);proof=F.certificate(e,rhs);Q0[-1].update(trail=proof,trail_size=len(proof));break
    k+=1;R=Q;B=C
    if not np.any(Q):break
 final=a.out.with_name(a.out.stem+('-EXACT.json' if not np.any(R) else f'-MOD2p{k}.json'));D=[np.array([[int(x) for x in T[i][j]] for i in K],dtype=np.int64) for j in range(3)];T0=[np.concatenate((D[j],B[j]),axis=0).tolist() for j in range(3)]
 with final.open('x') as q:json.dump(dict(n=sh,m=313,modulus=None if not np.any(R) else 1<<k,**dict(zip(('u','v','w'),T0))),q,separators=(',',':'));q.write('\n')
 with a.out.open('x') as q:json.dump(dict(native=a.native.name,anchors=J,unchanged_native_slots=K,local_jacobian_rank=len(F.G),local_jacobian_nullity=len(F.free),
     modular_power_reached=k,steps=Q0,explicit_result=str(final),exact=not np.any(R),scope='Particular Hensel path only; failed next step is a rigorous obstruction to that residue representative, not to all lifts with this binary support.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
