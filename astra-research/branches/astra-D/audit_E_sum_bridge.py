"""Independent sum/deviation bridge with no 1/m, including m=0."""
from collections import Counter
from functools import lru_cache as memo
from itertools import product
from pathlib import Path
import math,json,sys
D=Path(__file__).resolve().parent
E=D.parent/'astra-E'
sys.path.insert(0,str(E))
import five_cut_symbolic as S
import five_cut_transport as T
from sympy import symbols, Poly, ground_roots, QQ
z=symbols('m')
class Cut(S.Cut):
    def __init__(self,j,seed,axis=0,coord=None,mode=None):
        self.h=j;self.g=j-1;self.coord,mode=S.DELETIONS[j-1] if coord is None else (coord,mode);self.row=mode=='row';self.y=axis if self.row else (axis-1)%3
        self.p=[S.decode(g) for g in sorted(seed) if 'v0' not in g[1]]
        self.a=[g for g in sorted(seed) if 'v0' in g[1]]
        F=self.fixed=[(k,i) for k in range(2) for i in S.fixed] if j<=5 else S.row_options((axis+1)%3 if self.row else (axis-1)%3,j-1)
        assert (len(self.p),len(self.a))==(len(F),2)
        O=[(k,6) for k in range(2)]
        v0=[S.decode(t,6) for t in self.a];v1=[S.decode(t,7) for t in self.a]
        A=[[self.kappa(p,q) for q in F] for p in self.p]
        T=[[self.kappa(p,q) for q in O] for p in self.p]
        D=self.D=[[self.kappa(p,q) for q in F] for p in v0]
        E=[[self.kappa(p,q) for q in O] for p in v0]
        N=self.N=[[self.kappa(p,q) for q in O] for p in v1]
        m=S.m
        U=[[*row,*col] for row,col in zip(A,T,strict=True)]+[
            [*(m*v for v in Dr),*(a+(m-1)*b for a,b in zip(Er,Nr,strict=True))]
            for Dr,Er,Nr in zip(D,E,N,strict=True)]
        W=[[a-b for a,b in zip(Er,Nr)] for Er,Nr in zip(E,N)]
        self.blocks=U,W
        self.SI=S.inverse(U);self.DI=S.inverse(W)
    @memo(None)
    def bridge(self,u,v):
        known=tuple(S.vs(u[1],v[1]));b=max(known,default=5)+1
        Y={j:tuple(S.co(self.g,self.y,S.decode(q,j),u,v) for q in self.a) for j in (*known,b)}
        total=[sum((Y[j][i] for j in known),S.zero)+(S.m-len(known))*Y[b][i] for i in range(2)]
        Z=S.mv(self.SI,[S.co(self.g,self.y,p,u,v) for p in self.p]+total)
        c=[u+v for u,v in zip(S.mv(self.D,Z[:-2]),S.mv(self.N,Z[-2:]),strict=True)]
        x={j:tuple(S.mv(self.DI,[a-b for a,b in zip(v,c,strict=True)])) for j,v in Y.items()}
        return tuple(Z[:-2]),x,b
if __name__=='__main__':
    data=json.loads((E/'five-cut-death-seed.json').read_text())
    seeds,_=S.get_seed();O=[]
    for i,seed in enumerate(seeds,1):
        H=Cut(i,seed);S.cuts.append(H);P=set()
        for X,Y in zip(H.blocks,(H.SI,H.DI),strict=True):
            for A,B in ((X,Y),(Y,X)):
                assert all(S.dot(A[i],[B[j][k] for j in range(len(B))])==int(i==k) for i,k in product(range(len(A)),repeat=2))
                for x in A+B:
                    for q in x:
                        p=Poly(q.denom.as_expr(),z,domain=QQ).monic().as_expr()
                        P.add(str(p));assert not any(k.is_Integer and k>=0 for k in ground_roots(p,z))
        O.append(dict(stage=i,denominators=sorted(P)))
        print('checked inverses',O[-1],flush=True)
    tag_counts={d:Counter(T.symbolic(t,d) for t in T.labels(d)) for d in range(6,15)}
    for d,c in tag_counts.items():assert sum(c.values())==(8*d**3+36*d*d+34*d+12)//3
    for i,stage in enumerate(data['stages'],1):
        for tag,z0,c in stage:
            tag=(tag[0],tuple(tag[1]),tuple(tag[2]));q=S.decode(tag)
            assert all(S.co(i,z0,q,u,v)==0 for u,v in S.coords(q,z0,i))
            k=sum(a>=6 for a in q[1]);assert k in (0,1)
            for d,cs in tag_counts.items():assert cs[tag]==(1 if k==0 else d-6)
        O[i-1]['vanishing_orbits']=len(stage)
        print('checked orbit vanishing',O[i-1],flush=True)
    (D/'audit_E_sum_bridge_result.json').write_text(json.dumps({'proved_domain':'integer d>=6','S_m_domain':'m>=0','checks':O},indent=2)+'\n')
