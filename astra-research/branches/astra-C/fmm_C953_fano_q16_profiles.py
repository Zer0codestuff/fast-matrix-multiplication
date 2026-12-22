"""Small-bank profiles for the Fano selector; pure Python, no solver."""
import itertools,math
from collections import Counter

def perm(a,b,c):
    return [0,a,b,a^b,c,a^c,b^c,a^b^c]

def profiles():
    triple=[(a,b,c) for a,b,c in itertools.combinations(range(1,8),3) if a^b^c==0]
    group=[p for a,b,c in itertools.permutations(range(1,8),3)
           if len(set(p:=perm(a,b,c)))==8]
    out=[]
    for ordered in itertools.combinations_with_replacement(range(2,17),7):
        if math.prod(ordered)>=16**3: continue
        for seq in set(itertools.permutations(ordered)):
            sig=(0,*seq)
            if any(sig[a]*sig[b]*sig[c]<16 for a,b,c in triple): continue
            if any(tuple(sig[i] for i in p)<sig for p in group): continue
            # Best ordered basis forced to role slots 1,2,4, not a heuristic restriction.
            pairs=[(tuple(sig[i] for i in p),p) for p in group]
            match=min(pairs,key=lambda e:(e[0][1]*e[0][2]*e[0][4], e[0][1],e[0][2],e[0][4],e[0]))
            out.append(match[0][1:])
    assert len(out)==138==len(set(out))
    assert max(max(x[i] for i in (0,1,3)) for x in out)==3
    return sorted(out)

if __name__=='__main__':
    for p in profiles(): print(*p)
