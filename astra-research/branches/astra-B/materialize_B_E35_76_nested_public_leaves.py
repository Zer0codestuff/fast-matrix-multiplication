"""Exact nested E45/E49 leaves for the new C-lower 76x81x65 Winograd witness."""
from pathlib import Path
from itertools import product,permutations,accumulate
from fractions import Fraction as F
from collections import defaultdict
import json,gzip,hashlib,time,sys,subprocess
HERE=Path(__file__).resolve().parent;E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from sympy import Matrix
from merge_weighted_pairs_exact import load,read,write,normalize
from compose_E20_exact_rectangular import Smirnov40,permute,kron,pack
from E48_outer_flag_gauges import read as outer_read
from verify_E33_rank48_seed_and_color_fusion import parse
ROOT=HERE.parents[2]
DB={r['file']:r for r in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if r.get('file')}

def emit(S,W,tag):
 f=HERE/('x'.join(map(str,S))+f'_m{len(W)}_Q_B-C-lower76-{tag}.txt.gz');h=hashlib.sha256()
 with gzip.GzipFile(filename=str(f),mode='wb',mtime=0,compresslevel=3)as z:
    def put(v):h.update(v);z.write(v)
    class Sink:
        def write(self,q):put(q)
    put(f'FMMQ1 {" ".join(map(str,S))} {len(W)}\n'.encode())
    for w,G in W:write(Sink(),w,G)
 return dict(shape=S,archive=f.name,rank=len(W),sha256_uncompressed=h.hexdigest())

def raw(p):
 with gzip.open(p,'rt')as f:S,r=load(f);U=tuple(read(l)for l in f)
 assert len(U)==r;return S,U

def cert(S,T):
 D=defaultdict(F);a,b,c=S
 for w,G in T:
    for (i,u),(j,v),(k,z) in product(*G):D[i,j,k]+=w*u*v*z
 assert {q:z for q,z in D.items()if z}=={(i*b+j,j*c+k,k*a+i):1 for i,j,k in product(range(a),range(b),range(c))}
 return (a*b*c)**2

def cat(file,matrices_only=False):
 R=DB[file];u=[tuple(map(int,x.split('=')[0].strip()[1:]))for x in R['elements']];a,c=map(max,zip(*u))
 b=max(int(k[-1])for q in R['multiplications']for k in parse(q.split('=',1)[1].split(')*(')[0].strip()[1:],'a'));S=(a,b,c)
 assert sorted(S)==sorted(R['format']);T=outer_read(S,R)
 if matrices_only:return S,T
 return from_matrices(S,T)

def from_matrices(S,T):
 X=[tuple({i*S[(j+1)%3]+k:F(str(M[i,k]))for i,k in product(range(M.rows),range(M.cols))if M[i,k]}for j,M in enumerate(W))for W in T]
 result=pack(S,[(F(1),G)for G in X]);return result

def orient(S,K):
 U,W=S
 return permute(S,next(v for v in permutations(range(3))if tuple(U[i]for i in v)==tuple(K)))

def compose(S,T,W,leaves,tag,expected):
 assert S==(2,2,2);c0=cert(S,T);D=tuple(map(sum,W));pref=[tuple(accumulate((0,*U)))for U in W];V=[];manifest=[];sumrank=0
 for j,(w,G) in enumerate(T):
    F0=[tuple((i//2,i%2,v)for i,v in Z)for Z in G]
    K=tuple(min(max(W[k][a]for a,b,v in F0[k]),max(W[k][b]for a,b,v in F0[(k+2)%3]))for k in range(3));p=leaves[tuple(sorted(K))];_,X=orient(raw(p),K);sumrank+=len(X)
    Maps=[]
    for k in range(3):
        n=(k+1)%3;Maps.append([tuple(((pref[k][a]+x)*D[n]+pref[n][b]+y,v)for a,b,v in F0[k]if x<W[k][a] and y<W[n][b])for x,y in product(range(K[k]),range(K[n]))])
    t0=len(V)
    for z,Y in X:
        H=[];m=w*z
        for k,Z in enumerate(Y):
            Q=defaultdict(int)
            for i,v in Z:
                for h,u in Maps[k][i]:Q[h]+=u*v
            g,form=normalize(Q)
            if not g:break
            m*=g;H.append(form)
        if len(H)==3:V.append((m,H))
    manifest.append(dict(term=j,source=p,shape=K,count=len(X),live=len(V)-t0))
 assert sumrank==expected
 M=emit(D,V,tag);M.update(outer_exact_entries=c0,partitions=W,nominal=expected,leaves=manifest);return M

def run():
 t0=time.monotonic();L={};J={}
 for f in ('12x20x18_m2439_Q_B-pinned-band-leaf.txt.gz','2x7x7_m75_Q_B-pinned-band-leaf.txt.gz','12x19x19_m2502_Q_B-pinned-band-leaf.txt.gz','12x19x21_m2718_Q_B-pinned-band-leaf.txt.gz'):
    S,r=raw(f);L[tuple(sorted(S))]=f
 H,J0=Smirnov40();q0=cert(*H);H=orient(H,(3,6,3));I=cat('known/section7/3x4x7-r63-dumas_pernet_sedoglavic_2025-ac0e1ad.json');q1=cert(*I)
 J['12x18x21']=emit(*kron(H,orient(I,(4,3,7))),'kron40x63');J['12x18x21'].update(leaf_checks=[q0,q1],primary='https://fmm.univ-lille.fr/12x18x21.html');L[(12,18,21)]=J['12x18x21']['archive']
 J['12x21x21']=emit(*kron(H,orient(raw(L[(2,7,7)]),(7,2,7))),'kron40x75')
 # The order above gives (21,12,21); select the canonical stored cyclic dimension order.
 S=J['12x21x21']['shape'];assert tuple(sorted(S))==(12,21,21)
 L[(12,21,21)]=J['12x21x21']['archive']
 file='known/section2/2x2x2-r7-perminov_cr15_cn24_ZT_reduced-e498eb7.json';G=cat(file)
 J['24x36x41']=compose(*G,((12,12),(18,18),(21,20)),L,'E45-strassen',17397)
 D=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text());m=D[0];file=m['source']['file'];S,T=cat(file,True);print('E49 outer',file,S,flush=True)
 d=[Matrix(m['flags'][j][1][h][1])for j,h in enumerate((0,0,3))];I=[W.inv()for W in d]
 H=[tuple(I[j]*X[j]*d[(j+1)%3]for j in range(3))for X in T];G=from_matrices(S,H)
 J['24x40x40']=compose(*G,((12,12),(21,19),(21,19)),L,'E49-unbalanced',19374)
 J['seconds']=time.monotonic()-t0
 (HERE/'B-E35-C-LOWER-76-NESTED-LEAVES.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k=='seconds'else (v['shape'],v['rank'])for k,v in J.items()},flush=True)
if __name__=='__main__':run()
