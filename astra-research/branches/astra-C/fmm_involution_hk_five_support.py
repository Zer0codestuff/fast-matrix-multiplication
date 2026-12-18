"""All five-support HK completion candidates, via the exact Segre section and common minor."""
import argparse,json,glob
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import sympify
from fmm_involution_hk_circuit import dense_source
from fmm_involution_hk_support import exact_side,possible_support
from fmm_involution_hk_parametric import cut

def tags(B,old,pairs,side,limit=4):
    V=tuple(map(tuple,old[[i for i in pairs if i<11]].tolist()))
    structural=[]
    ex=set()
    for q in range(0,limit+1):
        for S in combinations(range(10),q):
            if 11 in pairs:
                if len(B)==2:
                    r,E1,E2=cut(V,S,B)
                else:
                    r=possible_support(V+(B[0],),S);E1=E2=frozenset()
            else:
                r=possible_support(V,S);E1=E2=frozenset()
            if r:
                mask=sum(1<<i for i in S)
                structural.append((mask,r,E1,E2))
                ex.update(E2)
    return structural,[None]+sorted(ex)

def comp(sides,es,J):
    low=[[],[]];high=[[],[]]
    for v in range(2):
        f=es[v]
        for M,r,E1,E2 in sides[v]:
            if f in E1:continue
            R=1 if f in E2 else r
            k=max(R,(M&J).bit_count())
            low[v].append((M,R))
            if M.bit_count()-k<2:high[1-v].append((M,M.bit_count()-k))
    D=[exact_side(low[i],high[i]) for i in range(2)]
    return all(z['possible'] for z in D),D

def trial(A,C,g,lim=4):
    K=[tuple(map(sympify,row)) for row in g['A']]
    Z=[tuple(map(sympify,zipper)) for zipper in g['C']]
    Z=[tuple(v[3*b+a] for a,b in product(range(3),range(2))) for v in Z]
    Ct=C.reshape(11,2,3).transpose(0,2,1).reshape(11,6)
    J=sorted(set.union(*(set(s) for s in g['basis_supports'])))
    if len(J)<=2:return []
    assert len(J)==4 and all(len(D) in (1,2) for D in (K,Z)),g
    # In each of the three maximal components, the only open possibility
    # has four old active coefficients, and all endpoints have at most two.
    m,n=len(K),len(Z)
    masks=np.array(g['basis_supports'],dtype=object)
    if m*n==2:assert all(len(p)==2 for p in masks) and not set(masks[0])&set(masks[1])
    else:assert m*n==4 and all(len(p)==1 for p in masks)
    out=[]
    for fix in combinations(range(12),2):
        pairs=[i for i in range(12) if i not in fix]
        basis=[p for p in J+[11] if p not in fix]
        checked=0;bad=0;some=[]
        if len(basis)<3:continue
        X,E=tags(K,A,pairs,0,lim);Y,F=tags(Z,Ct,pairs,1,lim)
        for B in combinations(basis,3):
            M=sum(1<<pairs.index(i) for i in B)
            for e in product(E,F):
                possible,cert=comp((X,Y),e,M)
                if possible:
                    some.append(dict(common_basis=B,exceptions=e,certificate=cert))
                else:bad+=1
                checked+=1
        out.append(dict(fix=fix,old_support=J,checked=checked,rejected=bad,potential=some))
    return out

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--limit',type=int,default=4);a=P.parse_args()
    paths={Path(f).name:f for f in glob.glob('../../../.local/ref/FastMatrixMultiplication/schemes/**/2x2x3_m11*.json',recursive=True)}
    o=[]
    for T in json.loads(Path('C-FMM-70-HK-projective-Segre-exact-cover.json').read_text()):
        A,Y,C,_=dense_source(paths[T['src']])
        for g in T['rectangles']:
            R=trial(A,C,g,a.limit)
            if not R:continue
            r=dict(src=T['src'],component=(len(g['A']),len(g['C'])),tested=sum(x['checked'] for x in R),rejected=sum(x['rejected'] for x in R),rows=R)
            o.append(r);print({k:v for k,v in r.items() if k!='rows'},flush=True)
            Path(a.out).write_text(json.dumps(o,indent=2))
