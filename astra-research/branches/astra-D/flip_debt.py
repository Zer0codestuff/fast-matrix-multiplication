"""Audit which two-product flips out of Wells can have a 3-adic vector cancellation."""
from verify_tensor import read
from pathlib import Path
import math,itertools,collections,json

def normal(fs,weight):
    ans=[]
    for f in fs:
        c2=math.gcd(*(a for _,a in f))*(1 if f[0][1]>0 else -1)
        assert abs(c2)>0
        weight*=c2;ans.append(tuple((i,a//c2) for i,a in f))
    return weight,ans

def get_mod(fs):
    a=tuple((i,v%3) for i,v in fs if v%3)
    assert a
    z=a[0][1]
    return z,tuple((i,(c*z)%3) for i,c in a)

def val3(n):
    v=0
    while n%3==0:n//=3;v+=1
    return v

def unit3(t):
    if val3(t.numerator)!=val3(t.denominator):return None
    return t.numerator*pow(t.denominator,-1,3)%3

def analyse(d,terms):
    t=[normal(f,w) for w,*f in terms]
    modulo=[list(map(get_mod,fs)) for _,fs in t]
    out={}
    for s in range(3):
        v,w=(s+1)%3,(s+2)%3
        G=collections.defaultdict(list);counts=collections.Counter();special=[]
        for i,(_,f) in enumerate(t):G[f[s]].append(i)
        for group in G.values():
            for i,j in itertools.combinations(group,2):
                counts['pairs']+=1
                zi,a=modulo[i][v];zj,b=modulo[j][v]
                yi,c=modulo[i][w];yj,e=modulo[j][w]
                ss=a==b;tt=c==e
                if ss or tt:counts['with_any_degeneracy']+=1;special.append([i,j,ss,tt])
                if ss and tt:
                    counts['proportional_on_both_other_mod3_axes']+=1
                    h=unit3(t[i][0]/t[j][0])
                    if h is not None and (-zi*zj*h-yj*yi)%3==0:
                        counts['double_possible']+=1
                if not(ss or tt):counts['regular_only']+=1
        out['UVW'[s]]=dict(counts=counts,special=special,nontrivial_groups=sum(len(g)>1 for g in G.values()))
    return out
d,t,r,l,h=read('../../../.local/ref/matmul/7x7x9_m313_Q.json')
ans=dict(input_sha=h,analysis=analyse(d,t),binding='first flip only')
path=Path('flip_debt_initial.json')
with path.open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
print(json.dumps({k:v['counts'] for k,v in ans['analysis'].items()}))
