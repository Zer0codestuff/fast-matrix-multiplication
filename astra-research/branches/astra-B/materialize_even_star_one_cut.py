"""Stream the established project one-unit even LITA restriction, exact Q."""
from pathlib import Path
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
from math import lcm,prod
import gzip,sys,json,hashlib,time
from compile_E35_odd_steiner import ROOT,construct
from solve_B1_quadratic_orbit_completion import System
from install_E51_column_aggregate import write,normalize

def run(n,r=2):
 t0=time.monotonic();d=n//2;U=construct.read_lita(ROOT/'.local/ref/lita.py');U._check_dimension=lambda n:None;P,Q=construct.basis(d);P,Q=tuple([tuple((j,int(x))for j,x in enumerate(V)if x)for V in W]for W in (P,Q));p0,_=construct.pivots(n,r,0);I=set(p0);a0=d+r
 def adapt(X):
    z=defaultdict(int)
    for i,w in X.items():
        u,v=divmod(i,n)
        for (u,p),(v,q) in product(P[u],Q[v]):z[u*n+v]+=int(w)*p*q
    return {i:v for i,v in z.items()if v}
 J={i:adapt(T[0][0])for i,T in enumerate(construct.square_terms(U,n))if i in I};assert set(J)==I;B=System()
 for i in p0:
    Y={};V={}
    for j,w in J[i].items():
        u,v=divmod(j,n)
        if u==a0:Y[v]=F(w)
        else:V[(u-int(u>a0))*n+v]=-F(w)
    assert B.add(Y,V,i)[0]==1
 Z=B.solution(n);den=lcm(*(x.denominator for U0 in Z for x in U0.values()));M=[{j:int(x*den)for j,x in U0.items()}for U0 in Z];rank=U.lita_rank(n)-7*d;stem=f'{n-1}x{n}x{n}_m{rank}_Q_B-EVEN-STAR-PRIMARY-ONE-CUT';name=stem+'.txt.gz';h=hashlib.sha256();seen=0;bad=0
 with gzip.GzipFile(filename=name,mode='wb',mtime=0,compresslevel=3)as z:
    class Sink:
        def write(self,q):h.update(q);z.write(q)
    f=Sink();f.write(f'FMMQ1 {n-1} {n} {n} {rank}\n'.encode());
    for T in construct.square_terms(U,n):
        A,B,C=[adapt(q[0])for q in T];L=defaultdict(int);N={}
        for i,x in A.items():
            u,v=divmod(i,n)
            if u==a0:
                for j,q in M[v].items():L[j]+=q*x
            else:L[(u-int(u>a0))*n+v]+=x*den
        for i,x in C.items():
            u,v=divmod(i,n)
            if v!=a0:N[u*(n-1)+v-int(v>a0)]=x
        L={i:F(x)for i,x in L.items()if x};B={i:F(x)for i,x in B.items()if x};N={i:F(x)for i,x in N.items()if x}
        if not (L and B and N):bad+=1;continue
        q=F(1,den*prod(g for _,g in T));W,_=None,None
        Z0=[normalize(X)for X in [L,B,N]];q*=prod(x for x,_ in Z0);write(f,q,tuple(Y for _,Y in Z0));seen+=1
 assert seen==rank and bad==7*d,(seen,rank,bad)
 O=dict(shape=[n-1,n,n],rank=rank,pivots=list(p0),fill_den=den,omitted=bad,archive=name,sha256_uncompressed=h.hexdigest(),seconds=time.monotonic()-t0,scope='primary.md one-row A fill after opposite C column deletion; exact sparse coefficient map')
 Path(stem+'-certificate.json').write_text(json.dumps(O,indent=2)+'\n');print(O,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
