#!/usr/bin/env python3
"""Audit every possible 4-slot Kruskal failure on the D858 arc."""
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import numpy as np
from flint import fmpz_poly,nmod_mat,fmpz_mat
import hashlib,json
from verify_D858_fixed_output_dps_tangent import ints
from verify_D858_fixed_output_dps_arc import den_strip,coeff
from verify_D823_DPS48_stochastic_rounding_variance import load

def rank4_factory(A):
    @lru_cache(maxsize=1500)
    def trip(i,j,k):
        X,Y,Z=[A[t]for t in (i,j,k)]
        def v(p,q,r):
            return ((X[p]*Y[q]-X[q]*Y[p])*Z[r]+(X[q]*Y[r]-X[r]*Y[q])*Z[p]+(X[r]*Y[p]-X[p]*Y[r])*Z[q])
        L={};P=[];g=fmpz_poly()
        for p,q,r in combinations(range(16),3):
            y=v(p,q,r);L[p,q,r]=y
            if y:
                zz=g.gcd(den_strip(y))
                if zz.degree()!=g.degree():P.append((p,q,r));g=zz
                if g.degree()==0:break
        assert g.degree()==0
        def sg(s):
            key=tuple(sorted(s))
            if key not in L:L[key]=v(*key)
            c=sum(s[a]>s[b]for a,b in combinations(range(3),2))
            return -L[key] if c%2 else L[key]
        return P,sg
    def r43(K):
        i,j,k,l=K;Z=A[l];P,sg=trip(i,j,k)
        g=fmpz_poly()
        for p,q,r in P:
            for s in range(16):
                if s in (p,q,r):continue
                f=sg((p,q,r))*Z[s]-sg((p,q,s))*Z[r]+sg((p,r,s))*Z[q]-sg((q,r,s))*Z[p]
                if f:g=g.gcd(den_strip(f))
                if g.degree()==0:return g
        return g
    return r43

def main():
    j=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients']
    triples=json.loads(Path('verify-D860-DPS48-arc-triple-kruskal.json').read_text())['axes'][2]
    bad3={tuple(k)for k,v in triples['polynomials'] if not v};assert len(bad3)==16
    Z=np.zeros((3,48,32),dtype=np.int64)
    for k in range(2):
        for i,x in j[k]['entries']:Z[k+1].reshape(-1)[i]=x
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()))
    Z[0]=np.column_stack((U,V));Z[2]+=Z[1];Z[1]+=Z[0]
    P=[[fmpz_poly(Z[:,i,x].tolist())for x in range(32)]for i in range(48)]
    A,B=[list(map(list,z))for z in zip(*[(p[:16],p[16:])for p in P])]
    gU=rank4_factory(A);gV=rank4_factory(B)
    wranks={};R=[];WC=W.tolist();maxN=0;badboth=0;checked=0
    for K in combinations(range(48),4):
        checked+=1
        b3=any(t in bad3 for t in combinations(K,3))
        data=[v for i in K for v in WC[i]]
        rr=nmod_mat(4,16,data,1009).rank()
        if rr<4:rr=fmpz_mat(4,16,data).rank()
        wr=2 if b3 else rr
        assert wr in (2,3,4)
        wranks[wr]=wranks.get(wr,0)+1
        if wr==4:continue
        g=gU(K);h=gV(K);maxN+=1
        def bad(z):return z.degree()!=0
        allowed=(not bad(g)and not bad(h)) if wr==2 else not bad(g.gcd(h))
        if not allowed:R.append(dict(slots=list(K),output_kruskal=int(wr),U_rankdrop=coeff(g),V_rankdrop=coeff(h),common_rankdrop=coeff(g.gcd(h))))
        badboth+=bad(g)and bad(h)
    out=dict(checked=checked,exact_W_kruskal_counts=wranks,polynomial_frontier_size=maxN,
             simultaneous_candidate_UV=badboth,unsettled_by_kruskal=R)
    assert checked==194580
    d=json.dumps(out,indent=2)+'\n';Path('verify-D861-DPS48-arc-quartet-kruskal.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),wranks,maxN,badboth,len(R),R[:4])
if __name__=='__main__':main()
