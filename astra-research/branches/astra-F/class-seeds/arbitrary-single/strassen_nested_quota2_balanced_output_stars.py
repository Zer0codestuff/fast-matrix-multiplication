#!/usr/bin/env python3
"""Output-only and minimum-rank selector graph capacity for q2,k6,(2,2,2)."""
from strassen_nested_quota2_three_two_one import out_atlas
from strassen_nested_seed49 import *
import argparse

@lru_cache(maxsize=16384)
def colorable(V,n):
    if n==0:return not any(V)
    W=[0]*6
    for u in V:
        for i in bits(u):W[i]|=u^(1<<i)
    # Only points appearing in some minimal-output-restriction support matter.
    G=tuple(sorted((i for i in range(6) if W[i]),key=lambda i:(-W[i].bit_count(),i)));c=[-1]*6
    def f(j,used):
        if j==len(G):return True
        k=G[j];blocked={c[i] for i in bits(W[k]) if c[i]>=0}
        for v in range(min(n,used+1)):
            if v in blocked:continue
            c[k]=v
            if f(j+1,max(used,v+1)):return True
        c[k]=-1;return False
    return f(0,0)

def stars():
    yield0=[]
    for c in range(1,16):
        A=sorted(x for x in range(1,16) if x!=(x^c) and x<(x^c));assert len(A)==7
        for x,y,z in combinations(A,3):
            if len(system_cols([c,x,y,z]))!=4:continue
            yield0.append((c,(x,x^c,y,y^c,z,z^c)))
    assert len(yield0)==420
    return yield0

def run(m):
    _,_,_,_,Z=out_atlas(m,with_matrices=True);F=[bitcode(t[m]) for t in F0];ST=stars();Y=Counter();SA=Counter();witness=[]
    for J,B in Z:
        B0=[xor_words(B[i] for i in bits(u)) for u in range(16)]
        proj=[[xor_words((b>>(4*j))&15 for j in bits(x)) for b in B0] for x in range(1,16)]
        n0=tuple((0,1,3,5,7)[len(z).bit_length()] for z in J)
        n1=[n0] if sum(n0)==7 else [tuple(r) for r in product(*(range(1,n+1) if n else (0,) for n in n0)) if sum(r)>=7]
        for c,V in ST:
            masks=[sum(1<<j for j,v in enumerate(V) if row[v]) for row in proj]
            L=[[r for x,r in enumerate(masks,1) if (x&f).bit_count()%2] for f in F]
            M=[min(r.bit_count() for r in x) for x in L]
            for n in n1:
                ty=tuple(sorted(x for x in n if x));Y[ty]+=1
                if any(a>b for a,b in zip(n,M)):continue
                SA[ty,'capacity']+=1
                if any(not colorable(tuple(sorted(set(x for x in L[i] if x.bit_count()==k))),k) for i,k in enumerate(n) if k):continue
                SA[ty,'selector_graph']+=1
                if len(witness)<30:witness.append({'output_by_leaf':J,'output_basis':B,'star':V,'central':c,'omissions':n,'thresholds':M})
    print(m,'output charts',len(Z),'all',dict(Y),'surviving',dict(SA),flush=True)
    U={'mode':m,'output_charts':len(Z),'counts':list(Y.items()),'surviving':list(SA.items()),'examples':witness}
    (H/f'strassen_nested_quota2_balanced_output_stars_m{m}.json').write_text(json.dumps(U,separators=(',',':'))+chr(10))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--mode',type=int,default=0);run(p.parse_args().mode)
