#!/usr/bin/env python3
"""Check newly compiled five-cubes for a strictly better ordinary doubled cube."""
from exterior_compile import *
sys.path.insert(0,str(B/'ultra-six-ten-rectangles'))
from group_rectangle_v3 import plane_seeds,subspace,intersect,graft,vectors,pivot_reduce,rank
from compile_rectangle_v2 import compile_with

def normalize(T):
    from paired_square import qprim
    out=[]
    for w,*V in T:
        A=[]
        for F in V:
            G,z=qprim(F);w*=z;A.append(G)
        out.append((w,tuple(A)))
    return tuple(sorted(out))

def recipe(T0):
    for h,sets in enumerate(plane_seeds(T0)):
        k=(h+1)%3
        D0=vectors(T0,h)
        for J0 in sorted(sets):
            J0=tuple(J0)
            if len(J0)>=4:
                yield T0,J0,h,'literal'
            U=subspace([dict(T0[j][1][h])for j in J0])
            V=subspace([dict(T0[j][1][k])for j in J0])
            j,C=intersect(D0,U,V,set(J0))
            if len(J0)+j<4:continue
            R,I=graft(T0,h,C)
            keep=[i for i in range(len(T0))if i not in {j for z,X,*_ in C for j,*_ in X}]
            if not all(i in keep for i in J0):continue
            I0=[keep.index(i)for i in J0]
            I0+=list(I)
            if len(I0)>=4:yield R,tuple(I0),h,'shared-output refactor'

if __name__=='__main__':
    seen={}
    for f in sorted(D.glob('5x5x5_r93*.fmm.gz')):
        d,T=e.load(f);assert d==(5,)*3 and len(T)==93;e.verify(d,T)
        S=normalize(T);X=frozenset(S)
        if X in seen:continue
        seen[X]=f
        H=[]
        for G,J,h,k in recipe(S):
            T0,L=compile_with(G,J,h);e.verify((10,)*3,T0)
            ring='Z'if all(w.denominator==1 and all(x.denominator==1 for A in F for x in A.values())for w,*F in T0)else'Q'
            H.append(dict(labels=J,mode=h,route=k,products=len(T0),ring=ring))
            if len(T0)<651:
                p=D/f'10x10x10_m{len(T0)}_{ring}_exterior-rectangle-{f.name.split(".")[0]}.fmm.gz'
                writes(p,(10,)*3,T0);H[-1]['witness']=p.name
        P=plane_seeds(S)
        print(json.dumps(dict(seed=f.name,triple_groups=list(map(len,P)),verified=n**6 if (n:=5)else 0,hits=H)),flush=True)
