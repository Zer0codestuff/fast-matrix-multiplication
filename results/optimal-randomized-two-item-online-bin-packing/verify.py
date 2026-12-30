from fractions import Fraction
from itertools import product
from functools import lru_cache
import random,json
N=10
def run(seq,mode):
    bins=[]; mate={}
    for i,x in enumerate(seq):
        s=2*x<=N
        pool=[j for j,b in enumerate(bins) if len(b)==1 and (2*seq[b[0]]<=N)!=s and seq[b[0]]+x<=N]
        if mode=="F" and not s or mode=="R" and s: pool=[]
        if not pool and s and mode in ("A","F"):
            pool=[j for j,b in enumerate(bins) if len(b)==1 and 2*seq[b[0]]<=N]
        if pool:
            j=max(pool,key=lambda j:(seq[bins[j][0]],-bins[j][0]))
            v=bins[j][0]
            if (2*seq[v]<=N)!=s: mate[v]=i;mate[i]=v
            bins[j].append(i)
        else: bins.append([i])
    assert sorted(i for b in bins for i in b)==list(range(len(seq)))
    assert all(1<=len(b)<=2 and sum(seq[i] for i in b)<=N for b in bins)
    return len(bins),mate
def offline(seq):
    S=[i for i,x in enumerate(seq) if 2*x<=N]
    L=[i for i,x in enumerate(seq) if 2*x>N]
    left=S[:]; mate={}
    for j in sorted(L,key=lambda j:-seq[j]):
        c=[i for i in left if seq[i]+seq[j]<=N]
        if c:
            i=max(c,key=lambda i:(seq[i],-i))
            left.remove(i);mate[i]=j;mate[j]=i
    return len(L)+(len(left)+1)//2,mate
def exact(seq,typ="ALL"):
    S=[i for i,x in enumerate(seq) if 2*x<=N]
    L=[i for i,x in enumerate(seq) if 2*x>N]
    @lru_cache(None)
    def f(j,mask):
        if j==len(L):return 0
        l=L[j]; best=f(j+1,mask)
        for k,s in enumerate(S):
            if mask>>k&1 or seq[s]+seq[l]>N:continue
            if typ=="F" and l>s or typ=="R" and s>l:continue
            best=max(best,1+f(j+1,mask|1<<k))
        return best
    return f(0,0)
def paths(seq,B,M):
    ps=[];used=set()
    for l,x in enumerate(seq):
        if 2*x<=N or l in B or l not in M:continue
        p=[l]; cur=l
        while cur in M:
            s=M[cur]
            assert s not in p
            p.append(s)
            if s not in B:
                ps.append(p); break
            cur=B[s]
            assert cur not in p
            p.append(cur)
    for p in ps:
        assert not used.intersection(p)
        used.update(p)
    assert len(ps)>=(len(M)-len(B))//2
    causal=[];shortcut=0
    for p in ps:
        k=1
        while k+2<len(p):
            if seq[p[k]]>=seq[p[k+2]]:
                assert seq[p[k-1]]+seq[p[k+2]]<=N
                del p[k:k+2];shortcut+=1
                k=max(1,k-2)
            else:k+=2
        assert len(p)>=4
        assert all(seq[p[k]]<seq[p[k+2]] for k in range(1,len(p)-2,2))
        assert all(seq[u]+seq[v]<=N for u,v in zip(p,p[1:]))
        s,l,q=p[-3:]; assert B[l]==s and q not in B
        assert q>max(s,l)
        causal.append((l,q))
    assert len({x for p in causal for x in p})==2*len(causal)
    return causal,shortcut
counters={"sequences":0,"actual_packs":0,"recomputed_offline":0,"directional_exact":0,"augmenting_paths":0,"shortcuts":0,"expected_bounds":0,"prefix_lower_cells":0}
def check(seq,do_exact):
    a,A=run(seq,"A"); b,B=run(seq,"B"); f,F=run(seq,"F"); r,R=run(seq,"R")
    opt,M=offline(seq); l=sum(2*x>N for x in seq);s=len(seq)-l
    u,v,w,z,m=map(lambda d:len(d)//2,[A,B,F,R,M])
    if do_exact:
        assert m==exact(seq) and w==exact(seq,"F") and z==exact(seq,"R")
        counters["recomputed_offline"]+=1;counters["directional_exact"]+=2
    p,h=paths(seq,B,M)
    assert len(p)>=m-v and u>=w>=len(p)
    assert w+z>=m and u+v>=m
    assert a==l+(s-u+1)//2 and b==l+s-v
    assert f==l+(s-w+1)//2 and r==l+s-z
    for x,y in [(a,b),(f,b),(f,r)]:
        assert 2*x+y<=4*opt+1
        assert 2*x+y<=3*(l-m)+4*(opt-(l-m))+1
        assert 3*min(x,y)<=4*opt+1
        counters["expected_bounds"]+=3
    counters["sequences"]+=1;counters["actual_packs"]+=4;counters["augmenting_paths"]+=len(p);counters["shortcuts"]+=h
for n in range(7):
    for seq in product((1,3,5,6,7,9),repeat=n):check(seq,True)
rng=random.Random(582916)
for n in range(1,121):
    for _ in range(15):check(tuple(rng.randint(1,10) for _ in range(n)),n<=12)
# Fixed indistinguishable-prefix lower: expected pair counts may be any real in [0,n/2].
# Check all multiples of 1/30 for even n, verify exact minimizer and endpoint tightness.
for n in range(2,202,2):
    best=Fraction(100)
    for p30 in range(0,15*n+1):
        p=Fraction(p30,30)
        t=max(2-2*p/n,1+p/n)
        assert t>=Fraction(4,3)
        best=min(best,t);counters["prefix_lower_cells"]+=1
    assert best==Fraction(4,3)
    a,A=run([4]*n,"A");b,B=run([4]*n,"B");assert 2*a+b==4*(n//2)
    a,A=run([4]*n+[6]*n,"A");b,B=run([4]*n+[6]*n,"B");assert 2*a+b==4*n
print(json.dumps(counters,sort_keys=True,indent=2))
