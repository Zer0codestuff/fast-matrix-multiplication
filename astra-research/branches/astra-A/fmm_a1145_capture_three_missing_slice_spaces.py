"""Enumerate the exact rank-19 near misses, marking a low-rank missing physical slice."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--ax',type=int,default=1);p.add_argument('--limit',type=int,default=160);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(274173)
Z=json.load(open(f'FMM-A1111-expanded-cross-packet-bank-{a.ax}.json'));B=Z['bank']
Q=json.load(open(f'FMM-A1114-exact-expanded-flat-recovery-{a.ax}-grouped.json'))
assert Q['closed_affordably'] and Q['distinct_candidates']==Q['rational_checks']['rank_evaluations']
assert Q['rational_checks']['dependent_Q']==int(Q['filter_summary'][Q['filter_summary'].index('deficient')+1])
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def rank(M):return flint.fmpq_mat([[str(z)for z in row]for row in M.tolist()]).rref()[1]
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def bit1(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
X,Y=map(read,(Z['bank_coordinates'],Z['target_coordinates']))
Wv=[tuple(x)for x in Z['quotient_classes']];L=[tuple(x)for x in Z['quotient_rows']];idx={v:i for i,v in enumerate(Wv)}
groups=collections.defaultdict(list);zero=[]
for j,v in enumerate(L):
    if any(v):groups[idx[v]].append(j)
    else:zero.append(j)
pool=set()
for l in Path(f'FMM-A1144-expanded-bank-three-outside-prefilter.log').open():
    if l.startswith('R '):
        _,_,mask,_=l.split();pool.add(int(mask,16))
assert len(pool)>=Q['distinct_candidates']
n0=Z['slice_rank'];k=Z['budget'];U=st([sp.Matrix(u)for u,v in B],len(B[0][0]));W=st([sp.Matrix(v)for u,v in B],len(B[0][1]));d1,d2=U.rows,W.rows
P=st([(U[:,j]*W[:,j].T).reshape(d1*d2,1)for j in range(len(B))],d1*d2)
I0=list(X.rref()[1]);F=P[:,I0]*X[:,I0].inv()
assert F*X==P
V=S=st(Y.columnspace(),Y.rows);U=F*S
ys=[]
for v in S.T.rref()[1]:
    ys.append(sp.eye(n0)[:,v%n0])
ys+=list(sp.eye(n0).columnspace())
for i,j in itertools.combinations(range(n0),2):
    for k0 in (-1,1):
        a0=sp.eye(n0)[:,i]+k0*sp.eye(n0)[:,j];ys.append(a0)
for _ in range(120):
    ii=rng.sample(range(n0),3);ys.append(sum((rng.choice((-1,1))*sp.eye(n0)[:,j]for j in ii),sp.zeros(n0,1)))
pool_c=[]
for q in ys:
    z=U*q;r=rank(z.reshape(d1,d2));pool_c.append((r,list(q),S*q,z))
pool_c.sort(key=lambda z:z[:2])
out=[];stats=collections.Counter();cfg=[]
for mask in sorted(pool,key=lambda M:(-sum(len(groups[i])for i in bit1(M)),M)):
    if time.monotonic()>deadline or len(out)>=a.limit:break
    J=sorted(zero+[j for i in bit1(mask)for j in groups[i]])
    Q0=flint.fmpz_mat([Wv[i]for i in bit1(mask)]).rank()
    if Q0!=Z['budget']:
        stats['spurious_modular_masks']+=1;continue
    H=X[:,J];r=rank(H);stats['maximal_flats']+=1
    if r!=Z['target']-3:continue
    q=H.row_join(S).rank()
    if q!=r+3:continue
    stats['rank17_intersect10']+=1
    I=list(H.rref()[1]);JD=[J[i]for i in I];HC=X[:,JD];N=st(HC.T.nullspace(),HC.rows).T
    c=next((x for x in pool_c if any(N*x[2])),None);assert c
    c1=next((x for x in pool_c if (N*c[2]).row_join(N*x[2]).rank()==2),None);assert c1
    c2=next((x for x in pool_c if (N*c[2]).row_join(N*c1[2]).row_join(N*x[2]).rank()==3),None);assert c2
    o=dict(bank_indices=JD,rank=r,missing_slice_rank=c[0],coefficients=write(c[2]),missing_slice=write(c[3].reshape(d1,d2)),second_missing_slice=write(c1[3].reshape(d1,d2)),second_rank=c1[0],third_missing_slice=write(c2[3].reshape(d1,d2)),third_rank=c2[0])
    out.append(o)
    if len(out)==1 or len(out)%20==0:print(len(out),dict(stats),'slice rank',c[0],flush=True)
result=dict(helpers=Z['helpers'],axis=a.ax,found=len(out),counts=dict(stats),total_modular_closures=len(pool),full_coverage=(stats['maximal_flats']==len(pool)),rank_distribution=dict(collections.Counter(z['missing_slice_rank']for z in out)),
            candidates=sorted(out,key=lambda z:(z['missing_slice_rank'],z['bank_indices'])))
with Path(f'FMM-A1145-near-affine-transverse-flats-{a.ax}.json').open('x')as file:json.dump(result,file,separators=(',',':'));file.write('\n')
print({k:v for k,v in result.items()if k!='candidates'},flush=True)
