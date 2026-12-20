"""Look for a true 20-product correction using the newly verified rank-one atoms."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',required=True)
p.add_argument('--mode',choices=('old7','old6-new1'),default='old7');a=p.parse_args();a.limit=1;a.offset=0
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a962_joint_same_axis_group_contacts.py').read_text();exec(s[s.index("s=Path('fmm_a951"):s.index('E=json.load')])
raw0=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text()
exec(raw0[raw0.index('def expand('):raw0.index('def compact(')].replace('def expand(', 'def expand_phys('))
s=Path('fmm_a993_widthsix_joined_affine_deformations.py').read_text()
exec(s[s.index('def lift20('):s.index('def iprim(')].replace('FMM-A993-Q-full','FMM-A1164-Q-full'))
Z=json.load(open('FMM-A1163-merged-saturated-segre-bank-1.json'));O=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'))
h=Z['helpers'];S=I+h;T=tuple(prim(q)for q in compact(S));B=Z['bank'];d,e=map(len,B[0])
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def bit1(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def rank(M):return flint.fmpq_mat(write(M)).rref()[1]
def mod(M,p=103):return np.array([[int(sp.numer(x))*pow(int(sp.denom(x))%p,-1,p)%p for x in row]for row in M.tolist()],dtype=np.int64)
def rk(Z,p=103):return flint.nmod_mat((Z%p).tolist(),p).rank()
X,Y=map(read,(Z['bank_coordinates'],Z['target_coordinates']))
V=mod(X)
W=[tuple(w)for w in Z['quotient_classes']];WV=np.array(W,dtype=np.int64)
old=[tuple(w)for w in O['quotient_classes']];w0={tuple(w):i for i,w in enumerate(W)}
Z0=[];groups=collections.defaultdict(list)
for j,r in enumerate(Z['quotient_rows']):
    if any(r):groups[w0[tuple(r)]].append(j)
    else:Z0.append(j)
weights=[len(groups[j])for j in range(len(W))];h0=len(Z0)
cache={};stats=collections.Counter();best=None;winner=None
def solve_atoms(j0):
    global best,winner
    cap=len(j0)
    if cap<20:return
    stats['rankmod_candidates']+=1
    r0=rk(V[:,j0]);stats['max_rankmod']=max(stats['max_rankmod'],r0)
    if r0<20:
        # Exact fallback covers near cases regardless of p-divisibility.
        if r0<19:return
        r0=rank(X[:,j0]);stats['exact_rank_checks']+=1
    if best is None or r0>best[0]:best=(r0,j0)
    if r0!=20:return
    Y0=X[:,j0];J=list(Y0.rref()[1]);M=Y0[:,J].gauss_jordan_solve(Y)[0];out0=[]
    for i,k in enumerate(J):
        if not any(M[i,:]):continue
        u,w=B[j0[k]];t=[u,bt(M[i,:]),w];out0.append(prim(t))
    assert len(out0)<=20 and expand(out0)==expand(T);winner=lift20(out0,S,f'expanded-{a.mode}')
def closure(Q):
    N,q=Q.nullspace()
    if q!=3:return None
    K=np.array([[int(N[i,j])for i in range(10)]for j in range(q)],dtype=np.int64)
    assert np.max(np.abs(K))<2**28
    ids=tuple(np.flatnonzero(~np.any(WV@K.T,axis=1)))
    stats['exact_quotient_closures']+=1
    return ids
def test(R):
    Z1=closure(flint.fmpz_mat(R))
    if Z1 is None or Z1 in cache:return
    cache[Z1]=True
    j0=sorted(Z0+[j for i in Z1 for j in groups[i]])
    solve_atoms(j0)
if a.mode=='old7':
    for l in Path('FMM-A1144-expanded-bank-three-outside-prefilter.log').open():
        if time.monotonic()>deadline or winner:break
        if not l.startswith('R '):continue
        _,b,mask,_=l.split();rows=[old[i]for i in bit1(int(b,16))]
        assert len(rows)==7
        stats['old_maximal_flats']+=1
        test(rows)
else:
    C=json.load(open('FMM-A1153-fast-spare-two-missing-slices-1.json'))['candidates']
    C+=json.load(open('FMM-A1136-rank18-one-missing-slice-subflats.json'))['candidates']
    new=[w for w in W if w not in set(old)]
    for l in C:
        left=[tuple(Z['quotient_rows'][j])for j in l['bank_indices']]
        P=sp.Matrix(left);I=list(P.T.rref()[1]);rows=[left[i]for i in I];assert len(rows)==6
        for w in new:
            if time.monotonic()>deadline or winner:break
            stats['old6_and_one_new']+=1;test(rows+[w])
        if time.monotonic()>deadline or winner:break
out=dict(helpers=h,bank=len(B),side=1,mode=a.mode,counts=dict(stats),best=best,witness=winner)
with Path(f'FMM-A1164-expanded-quotient-flats-1-{a.tag}.json').open('x')as file:json.dump(out,file,indent=2);file.write(chr(10))
print(out,flush=True)
