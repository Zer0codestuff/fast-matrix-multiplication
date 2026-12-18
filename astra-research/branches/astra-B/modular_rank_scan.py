"""Detect exact reductions of an FMMQ1 factorization in admissible prime characteristic."""
from collections import Counter,defaultdict
from functools import lru_cache
from pathlib import Path
import hashlib,csv,gzip,json,sys,math,random
from rectangular_cse import FMM

rng=random.Random(508)
def prime(n):
 assert n<2**64
 if n<2:return False
 for p in (2,3,5,7,11,13,17,19,23,29,31,37):
    if n%p==0:return n==p
 d=n-1;s=0
 while d%2==0:d//=2;s+=1
 for a in (2,325,9375,28178,450775,9780504,1795265022):
    if not a%n:continue
    y=pow(a,d,n)
    if y in (1,n-1):continue
    for _ in range(s-1):
        y=y*y%n
        if y==n-1:break
    else:return False
 return True
@lru_cache(maxsize=40000)
def factor(n):
 if n<2:return frozenset()
 if prime(n):return frozenset([n])
 for p in (2,3,5,7,11,13,17,19,23,29,31,37):
    if n%p==0:return factor(n//p)|frozenset([p])
 while True:
    c=rng.randrange(1,n);x=y=rng.randrange(2,n);k=1
    while k==1:
        x=(x*x+c)%n;y=(y*y+c)%n;y=(y*y+c)%n;k=math.gcd(x-y,n)
    if k<n:return factor(k)|factor(n//k)

def scan(ref):
 sh=ref['format'];pk=list((FMM/'schemes').glob(sh+'_*.gz'));assert len(pk)==1;p=pk[0];den=1;rows=[];sha=hashlib.sha256()
 with gzip.open(p,'rb') as f:
    h=f.readline();sha.update(h)
    tag,m,n,q,r=h.split();r=int(r);assert int(ref['products'])==r
    for line in f:
        sha.update(line);S=list(map(int,line.split()));den=math.lcm(den,S[1]);g=[abs(S[0])];x=2
        for _ in range(3):
            c=S[x];x+=1;G=math.gcd(*S[x+1:x+2*c:2]);x+=2*c;g.append(G)
        assert len(S)==x and all(z for z in g);rows.append(g)
 assert len(rows)==r and sha.hexdigest()==ref['sha256_uncompressed']
 P=defaultdict(list)
 for i,row in enumerate(rows):
    known=set()
    for a0 in row:
        a=a0
        while (t:=math.gcd(a,den))!=1:a//=t
        known.update(factor(a))
    for p0 in known:
        assert den%p0 and prime(p0) and any(x%p0==0 for x in row);P[p0].append(i)
 return dict(format=sh,rank_Q=r,denominator=den,source=p.name,sha256=sha.hexdigest(),primes={str(p0):dict(modular_upper_bound=r-len(z),zero_terms=z) for p0,z in sorted(P.items())})
if __name__=='__main__':
 names=set(sys.argv[1:]);R=[]
 for row in csv.DictReader(open(FMM/'results.csv')):
    if names and row['format'] not in names and '--all' not in names:continue
    o=scan(row);R.append(o)
    if o['primes'] or '--all' not in names:print(o['format'],o['rank_Q'],[(x,y['modular_upper_bound']) for x,y in o['primes'].items()],flush=True)
 Path('MODULAR-RANK-SCAN-'+('all' if '--all' in names else '-'.join(sorted(names)))+'.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
