"""Optimize the exact local binary support cost after any two quotient-leaking products."""
from fmm_a186_rank2_quotient_leaks import *

class Fiber:
    def __init__(self,U):
        self.coords=Coord(q for q,m,w in U);self.d=len(self.coords.B);self.L=[self.coords.to(q) for q,m,w in U];r,K=kernel(self.L);assert r==self.d
        self.C=[];self.cache={};d=self.d
        for J,G in K:
            h={0:(0,0)};l=len(J)-len(G)
            for i in J:
                x=self.L[i]|(U[i][1]<<d);h0=dict(h)
                for z,(s,t) in h.items():
                    y=z^x;c=h0.get(y)
                    if c is None or s+1<c[0]:h0[y]=(s+1,t|(1<<i))
                h=h0
            T=defaultdict(list)
            for z,(s,t) in h.items():T[z&((1<<d)-1)].append((z>>d,s,t))
            assert len(T)==1<<l
            self.C.append((J,T))
    def resid(self,Q):
        q=self.coords.to(Q)
        if q in self.cache:return self.cache[q]
        Z=assignment(self.L,q);assert Z is not None;R={0:(0,0)}
        for J,H in self.C:
            x=0
            for i in J:
                if Z>>i&1:x^=self.L[i]
            F={}
            for m,(w,t) in R.items():
                for z,s,h in H[x]:
                    i=m^z;c=F.get(i)
                    if c is None or w+s<c[0]:F[i]=(w+s,t|h)
            R=F
        self.cache[q]=R
        return R

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('native',type=Path);p.add_argument('matroid',type=Path);p.add_argument('saturation',type=Path);p.add_argument('leaks',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    D,Q,rep,S,P,base,axis,x0,order,u0=init(a.matroid,a.saturation)
    U=[]
    for q,z in P.items():
        assert rep(z)==(q,0);U.append((q,0,z));t=list(z);t[axis]^=x0;t=tuple(t);q1,m=rep(t);assert q1==q and m;U.append((q,m,t))
    sh,W=srcdata(a.native);full=[tuple(bits0(v) for v in w) for w in W];A=[i for i,w in enumerate(full) if w in base];assert len(A)==13
    X,Y=0,0
    for i in A:
        q,m=rep(full[i]);X^=q;Y^=m
    F=Fiber(U);B=json.loads(a.leaks.read_bytes());assert B['dimension']==17 and B['leaking_total']==24
    O=[];best=1000;found=None
    def to(t,l):
        u,v,w=t;z=[0,0,0]
        for k,r,x in zip(order,Q,(u^(u0 if l else 0),v,w)):z[k]=r.from0(x)
        return tuple(z)
    def audit(O,V,M):
        W0=list(O)+[U[i][2] for i in indices(V)]
        for v,z in matrix_split(M,D[1],D[2]):
            t=[0,0,0];t[axis]=x0;t[order[1]]=Q[1].from0(v);t[order[2]]=Q[2].from0(z);W0.append(tuple(t))
        T0=set()
        for i in A:T0.symmetric_difference_update(j for j,c in sp((W[i],1),sh) if c.denominator==1 and int(c)%2)
        for v in W0:
            x,y,z=map(list,map(indices,v));u,v0,w=[sh[j]*sh[(j+1)%3] for j in range(3)]
            T0.symmetric_difference_update((i*v0+j)*w+k for i,j,k in product(x,y,z))
        assert not T0
        return W0
    for k,H in enumerate(B['results']):
        assert len(H['leaking_pairs'])==1
        v,w=H['leaking_pairs'][0];q=int(H['sum_q_hex'],16);assert tprod(v,D)^tprod(w,D)==q
        G=F.resid(X^q);K=[]
        for i,j in product(range(2),repeat=2):
            a0,b0=to(v,i),to(w,j);q1,m1=rep(a0);q2,m2=rep(b0);assert q1^q2==q and F.coords.rem(q1)[0] and F.coords.rem(q2)[0]
            Z=Y^m1^m2
            s,r,a1,m=min((w+rankmat(m^Z,D[1],D[2])+2,rankmat(m^Z,D[1],D[2]),t,m^Z) for m,(w,t) in G.items())
            K.append(dict(lifts=[i,j],min_cost=s,matrix_rank=r,inside_outside_count=a1.bit_count()))
            if s<=best and (s<best or found is None):
                Q0=audit([a0,b0],a1,m);assert len(Q0)==s
                best=s;found=dict(index=k,lifts=[i,j],local_cost=s,all_atoms=[list(map(hex,t)) for t in Q0],leaking_atoms=[list(map(hex,t)) for t in [a0,b0]])
        O.append(dict(rank2_sum=k,matrices=len(G),scores=K));print(k,[x['min_cost'] for x in K],flush=True)
    with a.out.open('x') as q:json.dump(dict(native_anchors=A,census=str(a.leaks),pure_quotient_atoms=len(U),independent_lifts=4,
        tested_leakage_pairs=len(O),result_hist=Counter(s['min_cost'] for s0 in O for s in s0['scores']),best=best,witness=found,results=O,
        scope='Every supported two-leakage pair in rank-two quotient sums, both lifts. Exact independent residual matrix rank and complete DP for inside quotient products; at most two leakages overall.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
