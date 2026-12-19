#!/usr/bin/env python3
"""Binary-isotopy invariants separating verified nested Strassen-squared integral seeds."""
from pair49_shrink import *
from itertools import permutations

def field_trace(A,B,C):
    # trace((AB)C), row words use indices 4*i+j throughout.
    X=[(B>>(4*j))&15 for j in range(4)]
    v=0
    for i in range(4):
        b=sum(((C>>(4*j+i))&1)<<j for j in range(4))
        a=xor_words(X[j] for j in bits((A>>(4*i))&15))
        v^=(a&b).bit_count()%2
    return v
def r4(x):return len(system_cols(x>>(4*j)&15 for j in range(4)))
MODE=tuple(permutations(range(3)))
def canonical(T,steps=1):
    r=[[r4(x) for x in t] for t in T]
    tau=[field_trace(*t) for t in T]
    P=[]
    for i,a in enumerate(T):
      A=[]
      for j,b in enumerate(T):
        if i==j:A.append(0);continue
        v=0
        for z in range(1,7):
            v|=field_trace(*(b[m] if z>>m&1 else a[m] for m in range(3)))<<z
        A.append(v)
      P.append(A)
    out=[]
    for p in MODE:
        L=[sum(1<<sum(((z>>m)&1)<<i for i,m in enumerate(p)) for z in bits(j)) for j in range(128)]
        rd=[tuple(a[j] for j in p) for a in r]
        D=[(rd[i],tau[i]) for i in range(len(T))]
        for k in range(steps):
            D=[(D[i],tuple(sorted(Counter((L[P[i][j]],D[j]) for j in range(len(T)) if i!=j).items()))) for i in range(len(T))]
        out.append(tuple(sorted(Counter(D).items())))
    return min(out)
def exact(Q):
    K=Counter()
    for a,b,c in Q:
      for i,j,k in product([i for i,x in enumerate(a) if x],[j for j,x in enumerate(b) if x],[k for k,x in enumerate(c) if x]):
        K[i,j,k]+=a[i]*b[j]*c[k]
    E={(4*i+j,4*j+k,4*k+i) for i,j,k in product(range(4),repeat=3)}
    assert {x:v for x,v in K.items() if v}=={x:1 for x in E}

def main():
    D=json.loads((H/'strassen_nested_seed49_5081.json').read_text());A={}
    V=[]
    for i,d in enumerate(D):
        T=list(map(tuple,d['terms_mod2']));Z=d['factors_Z'];assert len(T)==len(Z)==49
        exact(Z);assert xor_words(rank1(*x,shape) for x in T)==goal
        h=canonical(T);A.setdefault(h,[]).append((i,d['id']))
        if i%50==49:print(i+1,'distinct certified profiles',len(A),flush=True)
    for h,L in A.items():
        V.append(L)
    nested = [d for d in D if d['id']==7][0]['terms_mod2']
    nf=canonical(nested);x=(H.parent.parent/'rank48-public/full_binary_rank49_population_flips.in').read_text().splitlines()
    T=[tuple(map(int,l.split())) for l in x[1:50]]
    dps=canonical(T);assert dps not in A
    output={'scheme_count':len(D),'profiles':len(A),'classes':V,'plain_nested_class':A[nf],
            'DPS_distinct':True,'defined_isotopy':'GL4(F2)^3 plus cyclic modes and reversal/transpose'}
    print('FINGERPRINTS',len(A),'out of',len(D),'using all directed two-term contractions',flush=True)
    (H/'strassen_nested_49_pair_fingerprints.json').write_text(json.dumps(output,separators=(',',':'))+chr(10))
if __name__=='__main__':main()
