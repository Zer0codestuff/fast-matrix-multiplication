#!/usr/bin/env python3
"""Orbit census for affine 48-term family under all pair-frame isotopies/parastrofies."""
from pairframe_isotopies import *
from collections import Counter
def mm(a,b):
    return sum(xor_words((b>>(4*j))&15 for j in range(4) if (a>>(4*i+j))&1)<<(4*i) for i in range(4))
def inv(a):
    rows=[((a>>(4*i))&15)|(1<<(4+i)) for i in range(4)]
    for j in range(4):
        k=next(i for i in range(j,4) if rows[i]>>j&1);rows[j],rows[k]=rows[k],rows[j]
        for i in range(4):
            if i!=j and rows[i]>>j&1:rows[i]^=rows[j]
    return sum((rows[i]>>4)<<(4*i) for i in range(4))
def main():
    H0=json.loads((H/'global_pairframe_switch_isotopies.json').read_text())
    M=[];A=set()
    for d,U in H0['frames']['AT47']['orientations'].items():
        for P,Q,R,c,*x in U['maps']:
            I=inv(P);f=lambda y:mm(mm(R,y),I)^c
            if d=='transpose':g=lambda y:trans(f(y))
            else:g=lambda y:f(y)
            b=g(0);C=[g(1<<j)^b for j in range(16)]
            # 4-byte evaluation table, avoiding repeated bit scans.
            pp=[[xor_words(C[4*j+i] for i in range(4) if v>>i&1) for v in range(16)] for j in range(4)]
            M.append((b,pp))
    def orbit(x):return {b^p[0][x&15]^p[1][x>>4&15]^p[2][x>>8&15]^p[3][x>>12] for b,p in M}
    G=json.loads((H/'global_pairspan_switches.json').read_text())
    root=frame(G[0]);centers=set(root[2]);R=Counter();S=Counter();out=[]
    for x in range(65536):
        if x in A:continue
        X=orbit(x);A.update(X)
        assert not X.intersection(centers) or X<=centers
        if X<=centers:S[len(X)]+=1
        else:R[len(X)]+=1
        out.append({'representative':x,'orbit_size':len(X),'rank47':X<=centers})
    assert len(A)==65536 and sum(k*v for k,v in S.items())==48
    print('center orbits',dict(S),'regular family orbits',dict(R),'number',sum(R.values()),flush=True)
    (H/'global_pairframe_regular_family_orbits.json').write_text(json.dumps({'switch':S,'regular':R,'orbits':out},separators=(',',':'))+'\n')
if __name__=='__main__':main()
