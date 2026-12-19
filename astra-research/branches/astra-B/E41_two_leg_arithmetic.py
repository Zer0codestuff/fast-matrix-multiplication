"""Compile E41 pure B pivots after the E38 A substitutions by a local arc palette."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,combinations
from functools import cache
import json
from complete_fmm_crop import rows
from e12_circuit import N
from E37_odd_deleted_row_fill import tkey
from scout_E37_pair_patch_arc_gauge import arcs

def arcs_B(tag):
    k,V,b=tag
    if k=='tri':V=V[-1:]+V[:-1]
    return arcs((k,V,b))

def apply_second(T,O,W,tags,K,Y,E,cube_pivots=False):
    assert tuple(sorted(K))==tuple(K);data=json.loads((E/'E38-odd-multishear-cubic-pair-identity.json').read_text());I={tkey(t):i for i,t in enumerate(tags)};A,C=rows(T[0]),rows(T[2]);B=T[1];old=O[1];Z=list(old);P=set();eq=eq0=Ccost=0;density=Counter();E0=[]
    @cache
    def pair(u,v,L):return sum((a*Y[k,u,v] for k,a in L),B.zero)
    for X in combinations(K,3):
        def cv(T):k,V,b=T;return tkey((k,tuple(X[i] for i in V),b))
        for U in data:
            V=tuple(U['orientation']);removed=cv(('cube',V,1) if cube_pivots else U['pivot']);assert removed not in I
            p=I[cv(('cube' if cube_pivots else 'tri',V,0))];assert p not in P;P.add(p)
            D={I[cv(t)]:F(w) for t,w in U['terms'] if t[0]!='edge' and cv(t)!=removed};assert len(D)==7 and D[p] in (-1,1)
            w0=D[p];D={i:c/w0 for i,c in D.items()}
            S=defaultdict(F)
            for i,c in D.items():
                assert W[i]==1
                for (j,a),(k,b) in product(A(O[0][i]).items(),C(O[2][i]).items()):S[j,k]+=c*a*b
            assert not any(S.values()),(X,V,sum(bool(x) for x in S.values()));eq+=len(S)
            e=0;shapes={}
            for i,c in D.items():
                if i==p:continue
                R=defaultdict(lambda:defaultdict(F))
                for j,u,v,s in arcs_B(tags[i]):R[u,v][j]+=s
                for j,u,v,s in arcs_B(tags[p]):R[u,v][j]-=c*s
                E0.append((i,p,c))
                if cube_pivots:shapes[i]=R;continue
                L=[(u,v,tuple((j,w) for j,w in sorted(Q.items()) if w)) for (u,v),Q in sorted(R.items()) if any(Q.values())];e+=max(0,len(L)-1)
                Z[i]=sum((pair(u,v,Q) for u,v,Q in L),B.zero).x
            if cube_pivots:
                from compact_cubic_A_palette import lower
                cyc=tuple(X[j] for j in V);G,e=lower(B,tuple(zip(cyc,cyc[1:]+cyc[:1])),shapes,(),pair,high=False)
                for i,w in G.items():Z[i]=w
            density[e]+=1;Ccost+=e
    L=rows(B)
    for i,p,c in E0:
        q=(N(B,old[i])-c*N(B,old[p])).x
        assert L(q)==L(Z[i]),tags[i];eq0+=len(L(q))
    assert len(E0)==6*len(P);assert len(P)==2*len(tuple(combinations(K,3)))
    return [tuple(x for j,x in enumerate(U) if j not in P) for U in (O[0],Z,O[2])],[w for j,w in enumerate(W) if j not in P],tuple(t for j,t in enumerate(tags) if j not in P),dict(pivots=len(P),exact_pair_rows=eq,exact_B_factor_coefficients=eq0,
            internal_B_adds=Ccost,internal_by_orientation=dict(density))
