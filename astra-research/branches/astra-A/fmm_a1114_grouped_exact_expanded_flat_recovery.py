"""Exact rational recovery after a verified modular mass upper-bound screen."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--ax',type=int,default=1);p.add_argument('--offset',type=int,default=0);p.add_argument('--tag',required=True);a=p.parse_args();a.limit=1
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a962_joint_same_axis_group_contacts.py').read_text();exec(s[s.index("s=Path('fmm_a951"):s.index('E=json.load')])
raw0=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text()
exec(raw0[raw0.index('def expand('):raw0.index('def compact(')].replace('def expand(', 'def expand_phys('))
s=Path('fmm_a993_widthsix_joined_affine_deformations.py').read_text()
exec(s[s.index('def lift20('):s.index('def iprim(')].replace('FMM-A993-Q-full','FMM-A1114-Q-full'))
Z=json.load(open(f'FMM-A1111-expanded-cross-packet-bank-{a.ax}.json'));h=Z['helpers'];S=I+h;T=tuple(prim(q)for q in compact(S))
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def rank(M):
    return flint.fmpq_mat([[str(z)for z in row]for row in M.tolist()]).rref()[1]
X,Y=map(read,(Z['bank_coordinates'],Z['target_coordinates']))
B=Z['bank'];q=Z['quotient_rank'];k=Z['budget'];m=Z['target'];n0=Z['slice_rank'];assert k+n0==m
W=list(map(tuple,Z['quotient_classes']));D=list(map(tuple,Z['quotient_rows']));W0={x:i for i,x in enumerate(W)}
slots=collections.defaultdict(list);zero=[]
for j,v in enumerate(D):
    if any(v):slots[W0[v]].append(j)
    else:zero.append(j)
weights=Z['cohort_weights'];assert len(zero)==Z['free_zero'] and all(len(slots[j])==t for j,t in enumerate(weights))
v0=max(max(abs(x)for x in w)for w in W)
assert v0<=2**62 and len(W)<=55 and q<=16 and X.cols==len(B)
print('BANK',len(B),len(W),q,k,len(zero),v0,flush=True)
lines=Path(f'FMM-A1112-expanded-cross-packet-bank-{a.ax}-prefilter.log').read_text().splitlines()
last=lines[-1].split();assert last[0]=='TOTAL'
seen=set();tested=set();stats=collections.Counter();best=None;winner=None;complete=(last[1]=='complete')
# Distinct modular closure masks are much fewer than independent bases.
# If their rational rank is k, every rational basis in the same class
# spans the same set, even when the candidate was found over another prime.
rich=collections.defaultdict(list);defi=[]
for l in lines[:-1]:
    kind,S0,*tail=l.split();S0=int(S0,16);assert S0.bit_count()==k
    if kind=='R':rich[int(tail[0],16)].append(S0)
    else:
        assert kind=='D'
        defi.append(S0)
del lines
print('GROUPS',len(rich),len(defi),flush=True)
def stream():
    for mask,J in sorted(rich.items(),key=lambda z:-sum(weights[i]for i in bits(z[0]))):
        if time.monotonic()>deadline:return
        M=flint.fmpz_mat([W[i]for i in bits(mask)])
        N,r=M.nullspace()
        if r==q-k:
            stats['candidates']+=len(J);stats['rich_merged']+=len(J)-1
            yield list(bits(mask))
        else:
            assert r<q-k
            for z in J:
                if time.monotonic()>deadline:return
                M=flint.fmpz_mat([W[i]for i in bits(z)]);N,r=M.nullspace();stats['candidates']+=1
                assert r==q-k
                K=[[int(N[i,j])for i in range(q)]for j in range(r)]
                yield [i for i in bits(mask)if all(sum(x*y for x,y in zip(W[i],nf))==0 for nf in K)]
    for z in defi:
        if time.monotonic()>deadline:return
        M=flint.fmpz_mat([W[i]for i in bits(z)]);stats['candidates']+=1
        if M.rank()!=k:stats['dependent_Q']+=1;continue
        N,r=M.nullspace();assert r==q-k
        K=[[int(N[i,j])for i in range(q)]for j in range(r)]
        yield [i for i in range(len(W))if all(sum(x*y for x,y in zip(W[i],nf))==0 for nf in K)]
for rows in stream():
    if time.monotonic()>deadline:complete=False;break
    J0=tuple(sorted(zero+[j for i in rows for j in slots[i]]))
    if J0 in seen:continue
    seen.add(J0)
    if len(J0)<m:stats['insufficient_rational_weight']+=1;continue
    H=X[:,list(J0)];r=rank(H);j=max(0,r+n0-rank(H.row_join(Y)));stats['rank_evaluations']+=1
    if best is None or j>best[0]:best=(j,list(J0),r)
    if j<n0:continue
    assert r<=m
    j=list(H.rref()[1]);W1=H[:,j].gauss_jordan_solve(Y)[0];u,v=[k for k in range(3)if k!=a.ax];V0=[]
    for i,k0 in enumerate(j):
        if not any(W1[i,:]):continue
        t=[None]*3;t[u],t[v]=B[J0[k0]];t[a.ax]=bt(W1[i,:]);V0.append(prim(t))
    assert len(V0)<=m and expand(V0)==expand(T)
    winner=lift20(V0,S,'expanded-mixed-'+str(a.ax));break
num_R=int(last[last.index('rich')+1]);num_D=int(last[last.index('deficient')+1])
if stats['candidates']!=num_R+num_D:complete=False
if last[1]=='complete':assert int(last[3])==math.comb(len(W),k)
out=dict(helpers=h,axis=a.ax,target=m,bank=len(B),filter_summary=last,rational_checks=dict(stats),closed_affordably=complete and winner is None,
         rank_seen=best,distinct_candidates=len(seen),witness=winner)
with Path(f'FMM-A1114-exact-expanded-flat-recovery-{a.ax}-{a.tag}.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
print(out,flush=True)
