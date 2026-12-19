"""Small input fixture for the binary two-bad-product certificate."""
from verify import D,states
import json,itertools,collections,math
P=json.loads((D/'universal11.json').read_text())['binary_witness']
W=[sum((x&1)<<j for j,x in enumerate(v)) for v in states]
N=len(W);assert N==283 and len(set(W))==N and all(W)
E={0:0}
for v in W:E[v]=1
for v,u in itertools.combinations(W,2):E.setdefault(v^u,2)
assert max(E.values())==2
def q(a,b):return sum(a<<(7*j) for j in range(9) if (b>>j)&1)
H=[q(*h) for h in P]
S={z:sum(((z&h).bit_count()%2)<<j for j,h in enumerate(H)) for z in E}
assert len({S[z] for z in W})==N and min(S[z].bit_count() for z in W)>=2
def wt(s,k):return [1,k+1,1+k+k*(k-1)//2][s]
def scan(size,tail):
    findings=[]
    for comb in itertools.combinations(range(11),size):
        weights=[0]*(1<<size);sizes=weights.copy()
        for v,c in E.items():
            n=S[v];s=0
            for i,j in enumerate(comb):s|=((n>>j)&1)<<i
            r=2-c;weights[s]+=wt(r,tail);sizes[s]+=1
            if r:
                for j in range(size):weights[s^(1<<j)]+=wt(r-1,tail);sizes[s^(1<<j)]+=1
            if r==2:
                for i,j in itertools.combinations(range(size),2):weights[s^(1<<i)^(1<<j)]+=1;sizes[s^(1<<i)^(1<<j)]+=1
        findings.append((max(weights),sum(w*w for w in weights),max(sizes),comb))
    return sorted(findings)
if __name__=='__main__':
    data={'corrections':dict(sorted(collections.Counter(E.values()).items())),'sphere_at_15':sum(wt(2-c,15) for c in E.values()),'sphere_at_16':sum(wt(2-c,16) for c in E.values())}
    print(json.dumps(data,indent=2))
    (D/'binary_two_cases.txt').write_text(str(len(E))+'\n'+'\n'.join(f'{v} {c}' for v,c in sorted(E.items()))+'\n')
    for s,k in ((9,7),(10,6),(11,6),(11,5)):
        f=scan(s,k);print(s,k,f[:3],flush=True)
        for ii,(a,b,c,com) in enumerate(f[:8]):
            ord=list(com)+[j for j in range(len(P)) if j not in com]
            (D/f'binary_prefix{s}x{k}_{ii}.txt').write_text('\n'.join(' '.join(map(str,P[j])) for j in ord)+'\n')
