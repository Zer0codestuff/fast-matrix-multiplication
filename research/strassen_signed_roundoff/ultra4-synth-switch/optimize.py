"""Small SDP diagonal trace discovery, every final proof checked by integer Bareiss."""
from pathlib import Path
import sys
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent/'ultra4-switched-roundoff'))
from verify import *
from grouped import pathgroups
from diag_opt import pd_bareiss
import subprocess
P=Path(__file__).resolve().parent
def opts(s,mask):
    B,A=base();T=(B,A)[s];o=[[],[],[]]
    row=mask>>1;inner=mask&1;col=row
    for a,M in enumerate(T):
        flip=[row*2+inner,inner*2+col,col*2+row][a]
        o[a]=[[v[j^flip]for j in range(4)]for v in M]
    assert brent(o,(2,2,2))==64
    return o
def shapes():
    return [[[[[(a,c)for a,c in enumerate(v)if c]for v in y]for y in opts(s,h)]for h in range(4)]for s in (0,1)]
def grouped_extra(word,h,extras,tab,ss):
    R=[[],[]]
    def f(j,s,u,v,last=0):
        if j==len(word):R[s].append((u,v));return
        t=tab[s][(extras[j-1]>>(2*last)&3)if j else 0]
        for r in range(7):
            if any(a==word[j]for a,b in t[2][r]):
                f(j+1,s^(h>>r&1),pair(u,t[0][r]),pair(v,t[1][r]),r)
    f(0,ss,[(0,1)],[(0,1)])
    return R
def parts(R):
    S=[]
    for k in (0,1):
        ids=sorted({i for r in R for i,a in r[k]});ix={i:j for j,i in enumerate(ids)}
        z=[[(ix[i],a)for i,a in r[k]]for r in R]
        w=[Q(len(r[1]),len(r[0]))for r in R]
        S.append((z,len(ids),w))
    return S
def grams(S,scale):
    G=[]
    A=[]
    for k,(Z,n,w) in enumerate(S):
        ww=[z*t if k==0 else 1/(z*t) for z,t in zip(w,scale)]
        den=math.lcm(*(u.denominator for u in ww))
        amounts=[int(den*u)for u in ww]
        Q0=[[0]*n for _ in range(n)];D=[0]*n
        for r,a in zip(Z,amounts):
            for i,x in r:
                D[i]+=a*abs(x)*len(r)
                for j,y in r:Q0[i][j]+=a*x*y
        G.append([[Q(x,den)for x in r]for r in Q0]);A.append([Q(x,den)for x in D])
    return G,A
def collect(k,mask,extra,full=False):
    P0=[0,4,3,2,1,6,5]
    ok=all(all((h>>(2*i)&3)==(h>>(2*j)&3)for i,j in enumerate(P0))for h in extra)
    if ok:symmetry(mask)
    qs=list(itertools.product(range(2 if ok and not full else 4),repeat=k));O=shapes();cache=[]
    for word in qs:
        t=[parts(R)for s in (0,1)for R in grouped_extra(word,mask,extra,O,s)]
        cache.append((word,t))
    return cache
def solve(X):
    inp='\n'.join(' '.join(map(str,[len(g),*[float(x)for r in g for x in r]]))for g in X)+'\n'
    s=subprocess.run([str(P/('diag_lapack' if '--lapack' in sys.argv else 'diag_opt'))],input=inp,text=True,capture_output=True,check=True)
    return [list(map(int,l.split()))for l in s.stdout.splitlines()]
def strict(H,d):
    q=math.lcm(*(x.denominator for r in H for x in r),100000)
    assert pd_bareiss([[int(int(i==j)*Q(d[i],100000)*q-x*q)for j,x in enumerate(r)]for i,r in enumerate(H)])
def balanced(cache,niter):
    rows=[]
    for word,S in cache:
        for t in S:
            Z,n,w=t[0];Y,m,_=t[1]
            row=[n,m,len(Z)]
            for R in (Z,Y):
                for v in R:row.extend([len(v),*[i for q in v for i in q]])
            rows.append(' '.join(map(str,row)))
    c=subprocess.run([str(P/'balance'),str(niter)],input='\n'.join(rows)+'\n',text=True,capture_output=True,check=True)
    return [[Q(int(t),100000)for t in l.split()]for l in c.stdout.splitlines()]
def fast_pd(items):
    def line(H,d):
        n=len(H)
        return ' '.join(map(str,[n,*[(Q(d[i],100000)*int(i==j)-x)*(1<<44)//1
             for i,r in enumerate(H)for j,x in enumerate(r)]]))
    inp='\n'.join(line(a,b)for a,b in items)
    c=subprocess.run([str(P/'residual_pd')],input=inp,text=True,capture_output=True,check=True)
    n,m=map(int,c.stdout.split());assert n==len(items) and m<2**42
    return n,m
def score(cache,policy=None,verify=True,niter=None,pd_fast=False):
    caps=[Q(0),Q(0)];ks=[Q(0),Q(0)];data=[];res=[]
    if policy is None:
        weights=balanced(cache,niter) if niter else [[Q(1)]*len(t[0][0])for _,S in cache for t in S]
        xw=iter(weights);X=[]
        for word,S in cache:
            for t in S:
                gas,_=grams(t,next(xw));X.extend(gas)
        b0=iter(solve(X));Xp=[];sc=[];pol=[];xw=iter(weights)
        for w,S in cache:
            for t in S:
                x,y=next(b0),next(b0)
                a=Q(round(10000*math.sqrt(sum(y)/sum(x))),10000)
                v=[a*x for x in next(xw)];sc.append(v)
                H,_=grams(t,v);Xp.extend(H)
        new=iter(solve(Xp));scale=iter(sc)
        for word,S in cache:
            pol.append([[[Qlist(a)for a in next(scale)],next(new),next(new)]for _ in S])
        policy=pol
    for (word,S),pol in zip(cache,policy,strict=True):
        tr=[]
        for t,(a,g1,g2) in zip(S,pol,strict=True):
            H,A=grams(t,[Q(*r)for r in a] if isinstance(a[0],list) else [Q(*a)]*len(t[0][0]));tr.append([Q(sum(g1),100000),Q(sum(g2),100000)])
            if verify:
                for i,(h,d,p) in enumerate(zip(H,(g1,g2),A)):
                    if pd_fast:res.append((h,d))
                    else:strict(h,d)
                    ks[i]=max(ks[i],max(x/(Q(y,100000))for x,y in zip(p,d)))
        for k in (0,1):
            caps[k]=max(caps[k],tr[0][k]+tr[2][k],tr[1][k]+tr[3][k])
        data.append([word,[list(map(Qlist,a))for a in tr]])
    if pd_fast and verify:print('exact residual check:',fast_pd(res),flush=True)
    return {'cap':list(map(Qlist,caps)),'K_sq':list(map(Qlist,ks)),'groups':data,'certificate':policy}
if __name__=='__main__':
    k,h=map(int,sys.argv[1:3]);extra=list(map(int,[a for a in sys.argv[3:]if not a.startswith('--')]))or [0]*(k-1);b=next((int(a.split('=')[1])for a in sys.argv[3:]if a.startswith('--balance=')),None)
    f=P/f"sdp_{k}_{h}_{'_'.join(map(str,extra))}{'-balanced'+str(b) if b else ''}.json.gz"
    cache=collect(k,h,extra)
    if '--verify' in sys.argv:
        d=json.loads(gzip.decompress(f.read_bytes()));x=score(cache,d['certificate'],pd_fast='--fast' in sys.argv);assert d==json.loads(json.dumps(x))
    else:
        d=score(cache,niter=b,pd_fast='--fast' in sys.argv);f.write_bytes(gzip.compress(json.dumps(d,separators=(',',':')).encode(),mtime=0))
    print(d['cap'],d['K_sq'],float(Q(*d['cap'][0])*Q(*d['cap'][1]))**(1/(2*k)))
