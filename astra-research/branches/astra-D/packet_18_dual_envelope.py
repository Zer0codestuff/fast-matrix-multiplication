"""All minimal residue bases: necessary single-clean lift test via dual hyperplanes."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import contextlib,io,json,sys
from collections import defaultdict,Counter
import numpy as np
from verify_tensor import read
from invariant_gauge import val3,norm
with contextlib.redirect_stdout(io.StringIO()):
 from packet_six_tangent_rank import flatten,echelon,projective
 from packet_six_hensel import coordinates as cin
 import packet_18_one_clean_tangent as P
S=P.ds;H=(P.ZZ//3)%3
# The residue supported entirely in the first coordinates; dividing by 3
# is used only in the sectors with one or more external coordinates.
sub=tuple(slice(0,s) for s in S)
Z0=P.ZZ[sub]%3
G0={}
for z in product(*(range(d) for d in S)):G0[z]=int(Z0[z])
B=flatten(G0,1,S);E=echelon(B);assert len(E)==7
L0={};GG=defaultdict(list)
E0={next(i for i,v in enumerate(r) if v):r for r in E}
def qt(v):
    u=P.quotient(v,E0)
    return tuple(u)
for c,a in product(projective(S[2]),projective(S[0])):
    t=tuple(u*v for u,v in product(c,a));q=qt(t)
    h=next((x for x in q if x),0)
    if h:GG[tuple(x*h%3 for x in q)].append((t,a,c))
    else:L0[t]=(t,a,c)

def test(i,k,L,include_rows=False):
    Rows=[t for t,*_ in L]
    K=echelon(Rows)
    if len(K)!=8:return None
    F0=[cin(t,K) for t in Rows];B0=[cin(t,K) for t in B]
    T_A=set();T_C=set();T_B={r for r in K};dual=0
    for z in projective(8):
        evals=[sum(a*b for a,b in zip(z,t) if a and b)%3 for t in F0]
        if len(echelon([v for t,v in zip(evals,F0) if not t]))!=7:continue
        dual+=1
        b=tuple(sum(a*b for a,b in zip(z,t) if a and b)%3 for t in B0)
        if not any(b):continue
        for e,(_,a,c) in zip(evals,L):
            if e:
                T_A.add(tuple(x*y%3 for x,y in product(b,c)))
                T_C.add(tuple(x*y%3 for x,y in product(a,b)))
    image=[P.basis(T) for T in (T_A,T_B,T_C)]
    rank=[]
    for j in range(3):
        q,p=(j+1)%3,(j+2)%3
        f0=np.moveaxis(P.sector(H,{j}),j,0)
        if (j,q,p)!=(j,*sorted((q,p))):f0=f0.transpose(0,2,1)
        res=[P.quotient(c.ravel(),image[j]) for c in f0]
        rank.append(len(echelon(res)))
    return dict(extension=i,direction=k,rankone_lines=len(L),dual_hyperplanes=dual,
        envelopes=[len(r) for r in image],external_sectors_mod_envelope=rank,
        impossible_with_at_most_one_extra_clean=(sum(bool(z) for z in rank)>1 or max(rank)>1),
        **({'envelope_rows':image} if include_rows else {}))

if __name__=='__main__':
    out=[]
    for i,(k,L) in enumerate(GG.items()):
        r=test(i,k,[*L0.values(),*L])
        if r:
            out.append(r)
            print({j:v for j,v in r.items() if j!='direction'},flush=True)
    assert len(out)==12
    (Path('packet_18_dual_envelope_result.json')).write_text(json.dumps(dict(sha=P.h,ids=P.ids,rows=out),indent=2)+'\n')
