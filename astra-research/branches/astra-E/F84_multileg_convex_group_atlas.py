"""Optimize single-axis common-factor grouping jointly across 3 legs (finite public scan).

Strict convex benefit f(x)=x-x**t. Some maximum solution assigns a full current
class at each step: choose class g of largest final load L; an incident term
assigned to h of load H<=L can move to g, improving f by Δf(L+1)-Δf(H)>0.
Thus no such term; remove the whole class and recurse. Subset classes dominated.
"""
from collections import Counter, defaultdict
import functools, hashlib, heapq, itertools, json, math, re, sys, time
from pathlib import Path
from fractions import Fraction
p=Path(__file__).parent
repo=p.parents[2]/'.local/ref/FastMatrixMultiplication/schemes'

def key(V):
    W=[(i,x) for i,x in enumerate(V) if x and x not in ('0','0/1')]
    if not W:return None
    if all(isinstance(z,int) for i,z in W):
        g=math.gcd(*(z for i,z in W));g=g if W[0][1]>0 else -g
        return tuple((i,z//g) for i,z in W)
    a=Fraction(str(W[0][1]));return tuple((i,Fraction(str(z))/a) for i,z in W)

def classes(T,r):
    H=[]
    for ax,leg in enumerate('uvw'):
        C=defaultdict(list)
        for i,V in enumerate(T[leg]):
            v=key(V)
            if v is None:return ()
            C[v].append(i)
        H.extend((sum(1<<int(i) for i in members),ax) for members in C.values() if len(members)>1)
    return H

def pop(x):return x.bit_count()
def bits(x):
    while x:
        y=x&-x;yield y.bit_length()-1;x^=y

def norm(G):
    out=[]
    for g in sorted(set(G),key=lambda x:-pop(x)):
        if g&(g-1) and not any(g&h==g for h in out):out.append(g)
    return out

def components(C):
    out=[];W=[]
    for g in C:
        x=g;V=[g];I=[]
        for i,h in enumerate(W):
            if x&h:x|=h;V+=out[i];I.append(i)
        for i in reversed(I):del W[i];del out[i]
        W.append(x);out.append(V)
    return list(zip(W,out))

def choose(G,t,nmax=18):
    ax={};V=[]
    for g,j in G:ax.setdefault(g,j);V.append(g)
    W=norm(V);n=max(map(pop,W),default=1);f=[i-i**t for i in range(n+1)];tot=0;z=[];big=0;state=0;maxc=0
    for w,C in components(W):
        maxc=max(maxc,len(C))
        if len(C)<=nmax:
            @functools.cache
            def rec(w):
                Z=norm(g&w for g in C);best=(0.,())
                for g in Z:
                    b,s=rec(w^g);b+=f[pop(g)]
                    if b>best[0]+1e-14:best=(b,(g,)+s)
                return best
            a,q=rec(w);state+=rec.cache_info().currsize;rec.cache_clear()
        else:
            big+=1;a=0.;q=()
            for k in (-1,0,1,2):
                H=[];u=w;b=0.
                while True:
                    g=max(C,key=lambda h:(f[pop(u&h)]*(1+0.12*(ax[h]==k)),h));h=u&g
                    if pop(h)<2:break
                    H.append(h);b+=f[pop(h)];u^=h
                if b>a:a=b;q=tuple(H)
        tot+=a
        for m in q:
            g=next(g for g in C if g&m==m);z.append((ax[g],m))
    assert all(not z[i][1]&z[j][1] for i in range(len(z)) for j in range(i))
    return tot,z,big,state,maxc

def e_root(s,P):
    a,b=2/3,1
    for _ in range(43):
        c=(a+b)/2
        if sum(v*(g/P)**c for g,v in s.items())>1:a=c
        else:b=c
    return 3*(a+b)/2

def run(nmax):
    n=0;t=math.log(14180)/math.log(32)/3;exp=[];bs=[];eall=0;nexact=0;tm=time.perf_counter();maxc=0;ledger=[]
    for f in repo.rglob('*.json'):
        m=re.match(r'(\d+)x(\d+)x(\d+)_m(\d+)',f.name)
        if not m:continue
        d=tuple(map(int,m.groups()[:3]));r=int(m.group(4));P=math.prod(d)
        if min(d)<2 or max(d)>nmax or r>4000 or 'F2' in f.name or 'F3' in f.name or 'complex' in f.name:continue
        if math.log(r)/math.log(P)>1.074:continue
        try:T=json.loads(f.read_text())
        except (ValueError,OSError):continue
        if T.get('z2') or 'uvw' in T or not all(k in T for k in ('u','v','w')) or any(len(T[k])!=r for k in ('u','v','w')):continue
        n+=1;G=classes(T,r)
        if not G:continue
        q,z,big,states,c=choose(G,t);maxc=max(c,maxc);nexact+=not big;eall+=states
        d0=max(sum(pop(g)-pop(g)**t for g,a in G if j==a) for j in range(3))
        hist=Counter(pop(g) for j,g in z);hist[1]=r-sum(pop(g) for j,g in z)
        assert hist[1]>=0
        sc=(r-q)/P**t
        js=dict(shape=d,rank=r, hist=hist,source=str(f.relative_to(repo)), exact_mask_tree=not big, max_component=c, states=states, score_at_local_exponent=sc, score_gain_from_best_single_mode=(q-d0)/P**t)
        if sc<1 or (q>d0+0.01 and len(bs)<50) or (q>d0+0.01 and js['score_gain_from_best_single_mode']>bs[0][0]) or len(exp)<50 or sc<-exp[0][0]:
            js.update(exponent=e_root(hist,P),nonsingleton_groups=[(j,list(bits(g))) for j,g in z])
            if sc<1: print('POSITIVE, MUST EXACTLY REPLAY',js,flush=True)
            heapq.heappush(exp,(-sc,n,js))
            if len(exp)>50:heapq.heappop(exp)
            if q>d0+0.01:
                heapq.heappush(bs,(js['score_gain_from_best_single_mode'],n,js))
                if len(bs)>50:heapq.heappop(bs)
        if n%250==0:print(n,nexact,eall,maxc,'best',-exp[0][0] if exp else None,'secs',time.perf_counter()-tm,flush=True)
    R=dict(scanned=n,combinatorial_exact=nexact,states=eall,max_component=maxc,best_pressure=[k[2] for k in sorted(exp,reverse=True)],max_multimode_improvement=[k[2] for k in sorted(bs,reverse=True)],scope='exact common-mode projective classes, arithmetic pressure score is numerical, components >18 classes use heuristic, not general MM rank')
    (p/f'F84-MULTILEG-COMMON-FACTOR-ATLAS-cap{nmax}.json').write_text(json.dumps(R,indent=2)+'\n')
    print(n,nexact,eall,maxc,R['best_pressure'][:2],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
