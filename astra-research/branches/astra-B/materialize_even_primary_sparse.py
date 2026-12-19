"""Memory-bounded exact replay of the archived project's established even two-cut formula."""
from pathlib import Path
from collections import defaultdict
from itertools import product
from fractions import Fraction as F
from math import prod,lcm,gcd
import sys,time,json,hashlib,gzip
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2];E=HERE.parent/'astra-E';sys.path.insert(0,str(ROOT));sys.path.insert(0,str(E))
import construct
from solve_B1_quadratic_orbit_completion import System
from five_cut_transport import labels
from merge_weighted_pairs_exact import normalize,write
def run(n,vertex=2,anchor=0):
    t0=time.monotonic();d=n//2
    U=construct.read_lita(ROOT/'.local/ref/lita.py');U._check_dimension=lambda n:None
    P,Q=construct.basis(d);P=[tuple((j,int(x))for j,x in enumerate(V)if x)for V in P];Q=[tuple((j,int(x))for j,x in enumerate(V)if x)for V in Q]
    a,b=construct.pivots(n,vertex,anchor);need=set(a)|set(b);terms={}
    def adapt(U):
        V=[]
        for D,v in U:
            A=defaultdict(int)
            for x,w in D.items():
                i,j=divmod(x,n)
                for ((u,p),(v0,q))in product(P[i],Q[j]):A[u*n+v0]+=int(w)*p*q
            V.append({i:x for i,x in A.items()if x})
        return V
    for i,W in enumerate(construct.square_terms(U,n)):
        if i in need:terms[i]=adapt(W)
    assert len(terms)==len(need)
    def split(W,p,m,n0,c,fill):
        # If fill, the variable is the row index; otherwise the column index.
        A={};B={}
        for h,x in W.items():
            i,j=divmod(h,n0)
            h0=i if fill else j
            if h0==c:A[j if fill else i]=x;continue
            u,v=(i-int(i>c),j)if fill else(i,j-int(j>c))
            B[u*(n0-int(not fill))+v]=x
        if p is None:return A,B
        D,H=p
        if D!=1:B={i:v*D for i,v in B.items()}
        for i,v in A.items():
            for h,z in H[i].items():
                s=B.get(h,0)+v*z
                if s:B[h]=s
                else:B.pop(h,None)
        return B
    def solve(P,I):
        H=System()
        for X,i in zip(P,I,strict=True):
            Y,Z=X
            assert H.add({k:F(w)for k,w in Y.items()},{k:F(-w)for k,w in Z.items()},i)[0]==1
        L=H.solution(n);D=lcm(*(x.denominator for U in L for x in U.values()))
        return D,[{j:int(x*D)for j,x in U.items()}for U in L]
    # First cut removes coordinate d+r from C col, fills A row.
    diff=d+vertex
    Y=solve([split(terms[i][0],None,n,n,diff,True)for i in a],a)
    # C's first-cut column is removed directly; second cut fills column r.
    C0=[split(terms[i][2],None,n,n,diff,False)[1]for i in b]
    Z=solve([split(W,None,n,n-1,vertex,False)for W in C0],b)
    tags=labels(d);ids={tag:i for i,tag in enumerate(tags)}
    merge={ids['edge',(anchor,vertex),(11,)],ids['edge',(vertex,anchor),(5,)]}
    pending=[];target=U.lita_rank(n)-16*d-1;h=hashlib.sha256()
    def nint(F0):
        s=gcd(*F0.values())
        return s,tuple((i,v//s)for i,v in sorted(F0.items()))
    out=HERE/f'{n-2}x{n}x{n}_m{target}_Q_B-primary-even-sparse.txt.gz'
    n0=0;counts=[0]*3
    tmp=out.with_suffix('.gz.part')
    with gzip.GzipFile(filename=str(tmp),mode='wb',mtime=0,compresslevel=3)as z:
        def put(q):h.update(q);z.write(q)
        class Sink:
            def write(self,q):put(q)
        O=Sink()
        put(f'FMMQ1 {n-2} {n} {n} {target}\n'.encode())
        for i,raw in enumerate(construct.square_terms(U,n)):
            A,B,C=adapt(raw);base=F(1,prod(int(d0)for W,d0 in raw)*Y[0]*Z[0])
            A=split(A,Y,n,n,diff,True);C=split(C,None,n,n,diff,False)[1]
            if not A or not C:counts[0]+=1;continue
            A=split(A,None,n-1,n,vertex,True)[1];C=split(C,Z,n,n-1,vertex,False)
            if not A or not C:counts[1]+=1;continue
            if i in merge:
                x,V=nint(A);y,W=nint(C);pending.append((base*x*y,tuple(V),B,tuple(W)))
                if len(pending)==1:continue
                xx,AA,BB,CC=pending[0];zz,Z0,B0,C0=pending[1];assert AA==Z0 and CC==C0
                T={u:xx*v for u,v in BB.items()}
                for u,v in B0.items():T[u]=T.get(u,F(0))+zz*v
                k,W=normalize(T);assert k
                write(O,k,(AA,W,CC));n0+=1;counts[2]+=1
            else:
                x,V=nint(A);y,W=nint(B);z0,J=nint(C);write(O,base*x*y*z0,(V,W,J));n0+=1
    assert n0==target and counts==[7*d,9*d,1],(n0,target,counts)
    tmp.replace(out)
    info=dict(shape=(n-2,n,n),rank=n0,proof='primary.md public project archived first two cuts and two-factor merge',d=d,raw_rank=U.lita_rank(n),counts=counts,archive=out.name,sha256_uncompressed=h.hexdigest(),seconds=time.monotonic()-t0)
    (HERE/(out.name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(info,indent=2)+'\n');print(info,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
