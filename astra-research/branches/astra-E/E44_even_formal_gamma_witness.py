"""Verify even-LITA gamma independently in all three modes and specialize fresh anchors."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,combinations,permutations
from pathlib import Path
from time import perf_counter
from math import lcm
import sys,json,gzip,hashlib
from five_cut_transport import HERE,ROOT,construct
from merge_weighted_pairs_exact import normalize
def data(n):
 U=construct.read_lita(ROOT/'.local/ref/lita.py');U._check_dimension=lambda n:None;D=n//2
 lift=U._Lift(n);z=U._Form({-1:1});lift.g+=z
 lift.column0=[x+z for x in lift.column0];lift.column1=[x-z for x in lift.column1];lift._adjusted={}
 rr=range(D+1)
 lift.rows={b:[U._Form.sum(lift.weight(k)*lift.entry(b,j,k) for k in rr) for j in rr] for b in (0,3)}
 lift.columns={b:[U._Form.sum(lift.weight(k)*lift.entry(b,k,i) for k in rr) for i in rr] for b in (0,3)}
 tag0=[]
 for tr in combinations(rr,3):
    for i,j,k in permutations(tr):
      for b in (0,3):
        if i<j<k or i>j>k:tag0.append(('cube',(i,j,k),b))
        tag0.append(('tri',(i,j,k),b))
 tag1=[('edge',(i,j),k) for u,v in combinations(range(D),2) for i,j in ((u,v),(v,u)) for k in range(12)]
 tag2=[('border',(i,),k) for i in range(D) for k in range(26)];tag3=[('center',(),k) for k in range(10)]
 R=[]
 for make,tags in ((U._triangles,tag0),(U._ordinary_edges,tag1),(U._boundary_edges,tag2),(U._center,tag3)):
    R.extend(zip(tags,make(lift),strict=True))
 return U,lift,R

def verify(n,R):
 t0=perf_counter();D=lcm(*(x.denominator*y.denominator*z.denominator for k,(x,y,z) in R));out=[]
 for j in range(3):
    u,v=(j+1)%3,(j+2)%3;P=defaultdict(int);cnt=0
    for g,V in R:
        s=V[j].numerators.get(-1,0)
        if not s:continue
        X,Y=V[u].numerators,V[v].numerators;s*=D//(V[j].denominator*V[u].denominator*V[v].denominator)
        for (i,a),(h,b) in product(X.items(),Y.items()):P[(i+1)*(n*n+1)+h+1]+=a*b*s
        cnt+=len(X)*len(Y)
    q=sum(bool(w) for w in P.values());print('mode',j,'rows',len(P),'nonzero',q,'contributions',cnt,'time',round(perf_counter()-t0,1),flush=True);out.append(dict(mode=j,rows=len(P),nonzero=q,contributions=cnt))
 J=dict(n=n,den=D,exact_checks=out,secs=perf_counter()-t0);(HERE/f'E44-even-formal-gamma-verification-n{n}.json').write_text(json.dumps(J,indent=2)+'\n');return sum(q['nonzero'] for q in out)==0

def specialize(n,U,lift,R,P):
 X=lift.signed_entry
 def ga(i,j):return (X(0,i,i)+X(1,i,j)+X(2,j,i)+X(3,j,j))/3
 G=ga(0,1);params=[ga(i,j)-G for i,j in P];T=[];tags=[]
 for g,V in R:
    Y=[];w=F(1)
    for j,A in enumerate(V):
        A0=dict(A.numerators);a=A0.pop(-1,0);H=U._Form(A0,A.denominator)
        if a:H+=F(a,A.denominator)*params[j]
        if not H:break
        z,W=normalize({i:F(v,H.denominator) for i,v in H.numerators.items()});Y.append(tuple(W));w*=z
    if len(Y)==3:T.append((w,Y));tags.append(g)
 suff='-'.join(''.join(map(str,p)) for p in P);f=HERE/f'{n}x{n}x{n}_m{len(T)}_Q_even_gamma_{suff}.txt.gz';h=hashlib.sha256()
 with gzip.GzipFile(filename=str(f),mode='wb',mtime=0,compresslevel=5) as z:
    def put(b):z.write(b);h.update(b)
    put((f'FMMQ1 {n} {n} {n} {len(T)}\n').encode())
    for w,V in T:
        X=[w.numerator,w.denominator]
        for Z in V:X.extend([len(Z),*(a for r in Z for a in r)])
        put((' '.join(map(str,X))+'\n').encode())
 (HERE/(f.name.removesuffix('.txt.gz')+'-tags.json')).write_text(json.dumps(tags)+'\n');print('data',P,'rank',len(T),'SHA',h.hexdigest(),flush=True)
if __name__=='__main__':
 n=int(sys.argv[1]);U,L,R=data(n);print('num raw',len(R),flush=True)
 if '--verify' in sys.argv:assert verify(n,R)
 if '--write' in sys.argv:
    for s in ((0,1,1,0,0,1),(0,1,1,2,2,0),(0,1,2,3,4,5)):
      if max(s)<n//2:specialize(n,U,L,R,list(zip(s[::2],s[1::2])))
