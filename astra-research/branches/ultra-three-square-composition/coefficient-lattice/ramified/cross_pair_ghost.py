#!/usr/bin/env python3
"""Quadratic ramified ghost between two independently chosen native rays."""
from collections import Counter
from functools import lru_cache
from itertools import product,combinations
import argparse,json,sys
from pathlib import Path
from quadratic import Span,cols,kernel,carry,seeds,bits,atoms,expand,Q,pol

def audit(T,label,cap):
    JC=cols(T);P,K=kernel(JC);S=Span()
    for z,x in P.values():S.put(z)
    W=carry(T);R=S.red(W);assert R
    stats=Counter();hits=[]
    @lru_cache(maxsize=None)
    def band(m,z):
        a,b=[i for i in range(3)if i!=m];s=[256,16,1]
        return tuple(S.red(sum(1<<(s[m]*k+s[a]*i+s[b]*j)for k in bits(z)))for i,j in product(range(16),repeat=2))
    def decomp(X):
        ans=0
        while w:=X&S.mask:
            j=(w&-w).bit_length()-1;xx,yy=P[j];X^=xx;ans^=yy
        assert not X
        return ans
    def cross(a,u,b,v,c,w):
        h=[0]*3;h[a]=u;h[b]=v;h[c]=w
        return atoms(*h)
    for a in range(3):
        b,c=[i for i in range(3)if i!=a];A,B=[sorted(set(t[i]for t in T))for i in (b,c)];native={(t[b],t[c])for t in T}
        for v,w in product(A,B):
            if (v,w) in native:continue
            stats['cross_pair_total']+=1
            E=[cross(a,1<<i,b,v,c,w)for i in range(16)]
            PP,KU=kernel([S.red(h)for h in E]);s=len(KU)
            if not s:continue
            stats[f'nonzero_ghost_fibre_{s}']+=1
            HU=[expand(decomp(cross(a,u,b,v,c,w)),len(T))for u in KU]
            # Uniform linear relaxation over every residue field extension:
            # the span of Q lifts, the mutual polars, and all ghost tangents.
            Y=Span()
            for i,z in enumerate(E):Y.put(S.red(z))
            for t in HU:Y.put(S.red(Q(T,t)))
            for x,y in combinations(HU,2):Y.put(S.red(pol(T,x,y)))
            for u in KU:
                for i in range(16):
                    Y.put(S.red(cross(a,u,b,1<<i,c,w)))
                    Y.put(S.red(cross(a,u,b,v,c,1<<i)))
            if Y.red(R):continue
            stats['linear_relaxation_pass']+=1
            if s>cap:
                hits.append({'free_mode':a,'rays':[v,w],'u_basis':KU,'status':'linear_only'});continue
            M=[0]
            for u in KU:M+=list(x^u for x in M)
            for u in M[1:]:
                stats['F2_Jacobian_tests']+=1
                t=expand(decomp(cross(a,u,b,v,c,w)),len(T));L=Span()
                for e in E:L.put(S.red(e))
                for i in range(16):
                    L.put(S.red(cross(a,u,b,1<<i,c,w)))
                    L.put(S.red(cross(a,u,b,v,c,1<<i)))
                C=Q(T,t)
                if L.red(S.red(C)^R):continue
                hits.append({'free_mode':a,'rays':[v,w],'u':u,'t':t,'status':'F2_jet_pass'})
    print(label,dict(stats),[(z['status'],z['rays'])for z in hits],flush=True)
    return {'seed':label,'stats':dict(stats),'candidates':hits}

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--seed');p.add_argument('--cap',type=int,default=10);p.add_argument('--data',type=Path);o=p.parse_args()
    ans=[audit(t,n,o.cap)for n,t,m in seeds()if not o.seed or o.seed==n]
    if o.data:
        with o.data.open('x')as f:json.dump(ans,f,indent=2);f.write('\n')
if __name__=='__main__':main()
