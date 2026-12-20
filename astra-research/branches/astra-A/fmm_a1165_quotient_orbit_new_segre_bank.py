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
exec(s[s.index('def lift20('):s.index('def iprim(')].replace('FMM-A993-Q-full','FMM-A1165-Q-full'))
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
# Beam/annealed exact-rank-directed q-flat moves starting from many real near states.
P0=103
Wm=(WV%P0).astype(np.int64)
memo={};done=set()
Scores=collections.Counter();physical_test=set()
def testmod(I):
    I=tuple(sorted(I));obj=memo.get(I)
    if obj is not None:return obj
    K,r=flint.nmod_mat(Wm[list(I),:].tolist(),P0).nullspace()
    if r!=3:return (0,0,0,I)
    N=np.array([[int(K[i,j])for i in range(10)]for j in range(3)],dtype=np.int64)
    Q=tuple(int(j)for j in np.flatnonzero(~np.any(Wm@N.T%P0,axis=1)))
    raw=tuple(sorted(Z0+[z for j in Q for z in groups[j]]))
    p=len(raw)
    if p<17:return (p,p,0,I)
    h0=rk(V[:,list(raw)]);Scores[h0]+=1
    obj=(h0,p,len(set(Q)-set(w0[v]for v in old)),I)
    memo[I]=obj
    if h0>=20 and I not in physical_test:
        physical_test.add(I);test([W[j]for j in I])
    return obj
seed0=[]
for f in ['FMM-A1126-near-affine-transverse-flats-1.json','FMM-A1139-near-affine-transverse-flats-1.json']:
    M=json.load(open(f))['candidates']
    if len(M)>100:rng.shuffle(M);M=M[:100]
    for e in M:
        Q=list(dict.fromkeys(w0[tuple(Z['quotient_rows'][j])]for j in e['bank_indices']if any(Z['quotient_rows'][j])))
        K=sp.Matrix([W[j]for j in Q]);p=list(K.T.rref()[1]);I=tuple(Q[i]for i in p)
        if len(I)==7:seed0.append(I)
Iold=set(w0[w]for w in old)
new=[j for j in range(len(W))if j not in Iold]
for _ in range(35):
    J=rng.sample(range(len(W)),7);I=tuple(J)
    if testmod(I)[0]>=7:seed0.append(I)
seed0=list(dict.fromkeys(tuple(sorted(t))for t in seed0))
queue=sorted([testmod(t)for t in seed0],reverse=True)
states=[];local_adv=0;iter0=0
while queue and time.monotonic()<deadline and winner is None:
    h,p,q,I=queue[0]
    if I in done:
        queue.pop(0);continue
    done.add(I);iter0+=1
    base=(h,p,q,I)
    nxt=[]
    for j in rng.sample(list(I),7):
        K=tuple(z for z in I if z!=j)
        for z in rng.sample(new, min(43,len(new))):
            if time.monotonic()>deadline or winner:break
            if z in K:continue
            u0=testmod(K+(z,))
            if u0[0]<h-2 or u0[3]in done:continue
            if u0[:3]>base[:3]:local_adv+=1
            nxt.append(u0)
        if time.monotonic()>deadline or winner:break
    queue=list({u[3]:u for u in queue[1:]+nxt}.values())
    queue.sort(reverse=True);queue=queue[:250]
    if iter0%32==0:print('EXTENSION_STATES',iter0,'cache',len(memo),'rank19',Scores[19],'rank20',Scores[20],flush=True)
d=dict(helpers=h if False else Z['helpers'],side=1,bank=len(B),new_classes=len(new),seed_flats=len(seed0),iterations=iter0,modular_flats=len(memo),
       exact_20_probes=len(physical_test),rank_counts=dict(Scores),advancing_exchanges=local_adv,witness=winner)
with Path(f'FMM-A1165-quotient-orbit-new-segre-{a.tag}.json').open('x')as file:json.dump(d,file,separators=(',',':'));file.write(chr(10))
print(d,flush=True)
