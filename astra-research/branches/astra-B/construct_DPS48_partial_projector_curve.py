"""Exact ambient rank48 curve from a rational projective stabilizer of 24 products."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from collections import Counter
import sys,time,json,gzip,hashlib
from flint import fmpq_mat
from projective_public import primitive
from scout_DPS48_partial_stabilizer import gauge_solve
from reconstruct_DPS48_full_tangent import get_data,froze
from install_E51_column_aggregate import normalize,write
from E35_odd_triangle_star_potential_materialize import verify
from slp_tools import calc,transpose,tensor_ok
from synth_DPS48_nonbaseline_two_driver import load

D0=Path('../astra-F/rank48-public').resolve()
sys.path.insert(0,str(D0))
from residual_public_rank16_ambient_axis_emit import sig

def tensor(F0,L):
    Q=[F(0)]*4096
    for r in L:
        U=[[ (i,v)for i,v in enumerate(F0[a][r])if v ]for a in range(3)]
        for (i,u),(j,v),(k,w) in product(*U):Q[(16*i+j)*16+k]+=u*v*w
    return Q
def transform(X,V):
    R=X*fmpq_mat([[w]for w in V]);return [F(int(R[i,0].numerator),int(R[i,0].denominator))for i in range(16)]
def add(A,B,c):return [x+c*y for x,y in zip(A,B,strict=True)]
def term(V):
    P=[primitive(U)for U in V];return tuple(j for j,k in P),P[0][1]*P[1][1]*P[2][1]
def trace(V):return [[a[:],b[:],[c[4*(i%4)+i//4]for i in range(16)]]for a,b,c in V]

def run():
    name='201';F0,d=get_data(name);I=fmpq_mat([[int(i==j)for j in range(16)]for i in range(16)]);Z=fmpq_mat(16,16)
    Q=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-EXACT-QUOTIENT.json').read_bytes());K=[]
    for T in Q['vectors']:
        U=[0]*2304
        for i,v in T:U[i]=int(v)
        K.append(U)
    J=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-SPARSE-SCOUT.json').read_bytes())
    X=next([int(v)for v in q['coords']]for q in J['top']if q['changed_frozen']>0)
    W=[sum(a*v for a,v in zip(X,x,strict=True))for x in zip(*K,strict=True)]
    U=[[W[(a*48+r)*16:(a*48+r)*16+16]for r in range(48)]for a in range(3)]
    L=[i for i in range(48)if any(any(U[a][i])for a in range(3))];fr=froze(F0)
    (A,B,C),rho=gauge_solve(F0,U,L)
    assert C==Z
    print('operator squares',A*A==-8*A,B*B==8*B,flush=True)
    assert A*A==-8*A and B*B==8*B
    PA=A/(-8);PB=B/8;assert PA*PA==PA and PB*PB==PB
    R0=tensor([F0[0],F0[1],F0[2]],L)
    A0=[transform(PA,V)for V in F0[0]];B0=[transform(PB,V)for V in F0[1]]
    RAB=tensor([A0,B0,F0[2]],L)
    assert tensor([A0,F0[1],F0[2]],L)==RAB
    assert tensor([F0[0],B0,F0[2]],L)==RAB
    old=[term(V)for V in zip(*F0,strict=True)];H0=Counter(old);sig0=sig([(w/d**3,T)for (T,w)in (term(T)for T in trace(list(zip(*F0,strict=True))))])
    U0=[]
    for t in (F(1),F(-1),F(2),F(1,2),F(3),F(1,3),F(-2),F(-1,2),F(3,2)):
        U=[list(V)for V in F0]
        for r in L:
            U[0][r]=add(F0[0][r],A0[r],1/t-1);U[1][r]=add(F0[1][r],B0[r],t-1)
        assert tensor(U,L)==R0
        Q0=tensor(U,range(48));assert all(Q0[(16*i+j)*16+k]==(d**3 if j//4==i%4 and k//4==i//4 and k%4==j%4 else 0)for i,j,k in product(range(16),repeat=3))
        V=[term(A)for A in zip(*U,strict=True)];SS=sig([(w/d**3,L0)for L0,w in (term(T)for T in trace(list(zip(*U,strict=True))))])
        item=dict(t=str(t),fingerprint_changed=SS!=sig0,changed_slots=sum(x!=y for x,y in zip(V,old,strict=True)),frozen_term_changes=sum(V[i]!=old[i]for i in fr),nnz=sum(sum(bool(v)for v in Q)for S in U for Q in S))
        if SS!=sig0:
            s=next(q for q in sorted(set(SS)|set(sig0))if SS[q]!=sig0[q]);item['nonisotopy_witness']=[s,sig0[s],SS[s]]
        if t!=1 and (t in (F(-1),F(2),F(1,2)) or SS!=sig0 and not any(q.get('nonisotopy_witness') for q in U0)):
            T=[]
            for Z in zip(*U,strict=True):
                V0=[Z[0],Z[1],[Z[2][4*(i%4)+i//4]for i in range(16)]]
                J0=[normalize(dict((i,v)for i,v in enumerate(V)if v))for V in V0]
                T.append((J0[0][0]*J0[1][0]*J0[2][0]/d**3,tuple(tuple(v)for w,v in J0)))
            nm=t.numerator;dm=t.denominator
            item['archive']=verify((4,4,4),T,f'4x4x4_m48_Q_B-DPS201-PARTIAL-PROJECTOR-t{nm}-d{dm}',[set(),set(),set()])
        U0.append(item);print(item,flush=True)
    def ser(R):return [[str(R[i,j])for j in range(16)]for i in range(16)]
    S=dict(source='DPS201',rank=48,partial_slots=L,partial_term_count=len(L),operator_ranks=[PA.rank(),PB.rank()],first_order_coordinates=X,projectors=[ser(PA),ser(PB)],partial_tensor_checks=8192,formula='A(t)=(I+(1/t-1)PA)A,B(t)=(I+(t-1)PB)B for the selected 24 products; C and all other products unchanged.',tests=U0,scope='nonzero rational parameter, exact Q, no smaller rank claimed, distinct invariant proves nonisotopy of the indicated specializations')
    Path('DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json').write_text(json.dumps(S,indent=2)+'\n')
if __name__=='__main__':run()
