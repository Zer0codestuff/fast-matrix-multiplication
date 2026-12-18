"""Find an improved shared circuit on two ordinary triangles on one common edge."""
from collections import Counter
from itertools import product
from pathlib import Path
import heapq,json,random,sys
from e12_cube_steiner import targets,canon

def metric(a,b):return min(sum(x!=s*y for x,y in zip(a,b)) for s in (-1,1))
R0=targets(0);R1=[(x,y+(4 if y>0 else -4),z+(4 if z>0 else -4)) for x,y,z in R0];R=R0+R1
Z=[i for i in range(-8,9) if i];A=list(product(range(1,5),Z,Z))
def mask(a):return sum(1<<j for j,t in enumerate(R) if metric(a,t)==1)
def go(width=12000,seed=1362):
    Q=[(a,mask(a)) for a in A if a not in R];Q=[(a,m) for a,m in Q if m]
    V,M=zip(*Q);H=[sum(1<<j for j,b in enumerate(V) if j!=i and (M[i]&M[j] or metric(a,b)==1)) for i,a in enumerate(V)]
    print('scope',len(V),Counter(m.bit_count() for m in M),Counter(n.bit_count() for n in H),flush=True)
    F={1<<i:(M[i],H[i]) for i in range(len(V))};rng=random.Random(seed);best=(0,0,0);bestsets={}
    for k in range(1,13):
        best_level=-999
        for B,(m,J) in F.items():
            val=m.bit_count()-k-1;best_level=max(val,best_level)
            if val>0 and (m not in bestsets or bestsets[m][0]<val):bestsets[m]=(val,B)
            if val>best[0]:best=(val,B,m)
        print('level',k,len(F),'best',best_level,best[0],flush=True)
        if best[0]>=3:break
        O={}
        for B,(m,J) in F.items():
            j=J&~B
            while j:
                v=j&-j;j-=v;t=v.bit_length()-1
                key=B|v
                if key not in O:O[key]=(m|M[t],J|H[t])
        if len(O)>width:
            def score(v):
                B,(m,J)=v
                return (m.bit_count(),(J&~B).bit_count(),rng.random())
            F=dict(heapq.nlargest(width,O.items(),key=score))
        else:F=O
    val,_,_=best
    # Merge disjoint sharing components; all remaining terminals can be computed directly.
    best0=(val,((best[2],best[1]),))
    L=list(bestsets.items())
    for i,(m,(g,b)) in enumerate(L):
        for n,(h,c) in L[i+1:]:
            if m&n==0 and g+h>best0[0]:best0=(g+h,((m,b),(n,c)))
    out=[]
    for m,B in best0[1]:
        out.append(dict(mask=m,helpers=[V[i] for i in range(len(V)) if B>>i&1],covered=[R[i] for i in range(len(R)) if m>>i&1]))
    data=dict(width=width,seed=seed,paid_gates=32-best0[0],savings=best0[0],components=out,terminals=R,
       scope=dict(helpers_nonzero_all_three_slots=True,neighbors_or_shared_terminal=True))
    print(data,flush=True)
    Path(f'E12-TWO-CUBE-BEAM-{seed}.json').write_text(json.dumps(data,indent=2)+'\n')
if __name__=='__main__':go(*map(int,sys.argv[1:]))
