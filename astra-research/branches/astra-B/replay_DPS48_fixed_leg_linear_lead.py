"""Verify new ambient DPS201 rational curves, fingerprints and matched arithmetic."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import json,time,sys
from flint import fmpq_poly,fmpq
from scout_DPS48_F37_curve_arithmetic import base,ref,candidate_events,emit,values
from construct_DPS48_partial_projector_curve import trace,term,sig
from reconstruct_DPS48_full_tangent import get_data,froze
from slp_tools import calc,transpose,tensor_ok,fmt,info
from install_E51_column_aggregate import normalize,write
from E35_odd_triangle_star_potential_materialize import verify

def fq(v):return fmpq_poly([fmpq(F(x).numerator,F(x).denominator)for x in v])
def rat(a,b):
    if not a:return (), (F(1),)
    g=a.gcd(b);a=a//g;b=b//g
    if not b[0]:raise ZeroDivisionError
    s=b[0];a=a/s;b=b/s
    f=lambda A:tuple(F(int(x.numerator),int(x.denominator))for x in A.coeffs())
    return f(a),f(b)

def run(limit=28):
    name='201';L=json.loads(Path('DPS48-FIXED-LEG-LINEAR-LEAD-201.json').read_bytes());F0,D=get_data(name);fr=froze(F0)
    sig0=sig([(w,T)for T,w in (term(T)for T in trace(list(zip(*ref,strict=True))))]);H0=[term(V)for V in zip(*ref,strict=True)];U=[]
    for row in L:
        a,b,c=row['linear_phase'],row['recovered_phase'],row['fixed_phase'];S=row['rational_solution'];g=fq(S['denominator'])
        Z0=row['linear_direction'];W=[]
        for r in range(48):
            Q=[]
            for j in range(3):
                if j==a:
                    Q.append([rat(fq((u,F(v))),fq((D,)))for u,v in zip(F0[a][r],Z0[r],strict=True)])
                elif j==b:
                    Q.append([rat(fq(f),g*D)for f in S['nume'][r]])
                else:
                    Q.append([rat(fq((v,)),fq((D,)))for v in F0[c][r]])
            W.append(Q)
        assert values(W,F(0))==ref
        E=candidate_events(W)
        for t in (F(1),F(-1),F(2),F(-2),F(1,2),F(-1,2),F(1,4),F(-1,4),F(1,8),F(-1,8)):E[t]+=2
        R=[];tm=time.monotonic();arch=None
        for t,ct in sorted(E.items(),key=lambda z:(-z[1],max(abs(z[0].numerator),z[0].denominator)))[:limit]:
            try:V=values(W,t)
            except ZeroDivisionError:continue
            if any(not any(v)for U0 in V for v in U0):continue
            assert tensor_ok(V[0],V[1],list(zip(*V[2],strict=True)))==[0,0,0]
            Q=[term(V0)for V0 in zip(*V,strict=True)]
            SS=sig([(w,T)for T,w in (term(T)for T in trace(list(zip(*V,strict=True))))])
            ops=[emit(S,A)for S,A in zip(base,V,strict=True)];cost=sum(v for _,v in ops)+32
            K=dict(t=str(t),local_arithmetic=cost,slot_costs=[v for _,v in ops],event=ct,frozen_changes=sum(Q[i]!=H0[i]for i in fr),nnz=sum(sum(bool(x)for x in U0)for A in V for U0 in A))
            if SS!=sig0:
                u=next(k for k in sorted(set(SS)|set(sig0))if SS[k]!=sig0[k]);K['nonisotopy_witness']=[u,sig0[u],SS[u]]
                if arch is None:
                    QQ=[]
                    for X in zip(*V,strict=True):
                        Z=[X[0],X[1],[X[2][4*(i%4)+i//4]for i in range(16)]]
                        A=[normalize({i:x for i,x in enumerate(v)if x})for v in Z]
                        QQ.append((A[0][0]*A[1][0]*A[2][0],tuple(tuple(X)for w,X in A)))
                    f=f"4x4x4_m48_Q_B-DPS201-FIXED-LEG{c}-RAY{row['ray']}-LEAD{a}-t{t.numerator}-d{t.denominator}"
                    arch=verify((4,4,4),QQ,f,[set(),set(),set()]);K['physical']=arch
            if cost<201:
                V0=[S for S,v in ops]
                for n,S in zip(('L','R','Pt','P'),(*V0,transpose(V0[2])),strict=True):Path(f"DPS48-FIXED-LEG{c}-RAY{row['ray']}-LEAD{a}-{n}.slp").write_text(fmt(S))
            R.append(K);print(a,b,c,K,time.monotonic()-tm,flush=True)
        U.append(dict(ray=row['ray'],fixed_leg=c,linear_leg=a,events=len(E),arithmetic=sorted(R,key=lambda q:q['local_arithmetic']),first_new_archive=arch))
        Path('DPS48-FIXED-LEG-LINEAR-LEAD-201-ARITHMETIC.json').write_text(json.dumps(U,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 28)
