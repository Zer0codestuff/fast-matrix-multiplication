"""Combine independent exact DPS201 directions into a two-parameter Q surface."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product
import json,time,sys,hashlib
from flint import fmpq,fmpq_poly,fmpq_mat
from reconstruct_DPS48_full_tangent import get_data,froze
from construct_DPS48_partial_projector_curve import trace,term,sig
from replay_DPS48_fixed_leg_linear_lead import fq,rat
from scout_DPS48_F37_curve_arithmetic import ref,base,values,emit
from slp_tools import calc,transpose,tensor_ok,fmt,info,UNIT
from install_E51_column_aggregate import normalize
from E35_odd_triangle_star_potential_materialize import verify

def fm(w):return F(int(w.numerator),int(w.denominator))
def mat(A):return fmpq_mat([[fmpq(F(v).numerator,F(v).denominator)for v in R]for R in A])
def vec(A):return [fm(A[i,0])for i in range(A.nrows())]
def outpair(ss):
    W=Counter()
    for r,V in enumerate(ss):
        for j,s in enumerate(V[2]):
            if not s:continue
            for i,a in enumerate(V[0]):
                if not a:continue
                for k,b in enumerate(V[1]):
                    if b:W[i,k,j]+=a*b*s
    return {p:w for p,w in W.items()if w}

def main():
    H=json.loads(Path('DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json').read_bytes());L=H['partial_slots'];K=[r for r in range(48)if r not in L]
    pfile='DPS48-FIXED-LEG-LINEAR-LEAD-201.json';J=json.loads(Path(pfile).read_bytes())
    Y=next(R for R in J if (R['fixed_phase'],R['ray'],R['linear_phase'])==(1,3,2));A,D=get_data('201')
    Sn=Y['rational_solution'];g=fq(Sn['denominator']);c=[[F(v)for v in R]for R in Y['linear_direction']]
    P,Q=[mat(W)for W in H['projectors']]
    S=[];U=[]
    for r in range(48):
        S.append([[(fq(f),g*D)for f in Sn['nume'][r]],[(fq((v,)),fq((D,)))for v in A[1][r]],[(fq((x,y)),fq((D,)))for x,y in zip(A[2][r],c[r],strict=True)]])
        U.append([[rat(a,b)for a,b in R]for R in S[-1]])
    assert values(U,F(0))==ref
    wmax=Sn['degree'][0]+1
    checks=[];R=mat([[int(i==j)for j in range(16)]for i in range(16)]);Z=fmpq_mat(16,16)
    B=[mat([[F(v)]for v in A[1][r]])for r in L]
    for k in range(wmax+1):
        a0=mat([[F(Sn['nume'][r][i][k])if k<len(Sn['nume'][r][i])else F(0)for r in L]for i in range(16)])
        a1=mat([[F(Sn['nume'][r][i][k-1])if 0<=k-1<len(Sn['nume'][r][i])else F(0)for r in L]for i in range(16)])
        nonzero=0
        for ell in range(16):
            T0=mat([[A[2][r][ell]*fm(b[j,0])for j in range(16)]for r,b in zip(L,B,strict=True)])
            T1=mat([[c[r][ell]*fm(b[j,0])for j in range(16)]for r,b in zip(L,B,strict=True)])
            T=a0*T0+a1*T1
            X=P*T;Y0=T*Q.transpose();Y1=X*Q.transpose()
            assert X==Y0 and X==Y1,(k,ell)
            nonzero+=sum(bool(T[i,j])for i,j in product(range(16),repeat=2))
        checks.append(nonzero)
    Jstep=dict(degree=Sn['degree'],commutator_coefficient_checks=2*16**3*(wmax+1),coefficient_nonzeros=checks,common_denominator='g(s) D^3')
    assert P*P==P and Q*Q==Q
    # Infinitesimal quotient rank two: directions in previously certified normalized chart.
    rays=json.loads(Path('DPS48-FIXED-LEG-PARTIAL-STABILIZERS.json').read_bytes())
    v=list(map(int,rays[3]['coords']));w=[0,0,1,0,1,0,0,0,0,0]
    assert mat([v,w]).rank()==2
    Jstep.update(quotient_ray_coords=[v,w],quotient_rank=2)
    I=set(L);F0=[term(V)for V in zip(*ref,strict=True)];fr=froze(A);E=[]
    def SS(V):return sig([(z,T)for T,z in (term(T)for T in trace(list(zip(*V,strict=True))))])
    for s,t in ((F(0),F(1)),(F(0),F(2)),(F(1,4),F(1)),(F(1,4),F(2)),(F(-1,4),F(-1)),(F(2,7),F(1,2))):
        V=values(U,s)
        for j,K0 in enumerate((P,Q)):
            Fp=fmpq((1/t if j==0 else t).numerator,(1/t if j==0 else t).denominator)-1
            V[j]=[tuple(vec((R+K0*Fp)*mat([[x]for x in q])))if k in I else q for k,q in enumerate(V[j])]
        assert tensor_ok(V[0],V[1],list(zip(*V[2],strict=True)))==[0,0,0]
        hist=SS(V);de=[r for r,X in enumerate(zip(*V,strict=True))if term(X)!=F0[r]]
        S=dict(s=str(s),t=str(t),supported=len(de),frozen_changes=len(set(de)&set(fr)),trace_minus_one=hist['-1'])
        if s and t!=1:
            Qs=[]
            for X,Y0,Z0 in zip(*V,strict=True):
                zz=[Z0[4*(i%4)+i//4]for i in range(16)]
                N=[normalize({i:x for i,x in enumerate(v)if x})for v in (X,Y0,zz)]
                Qs.append((N[0][0]*N[1][0]*N[2][0],tuple(tuple(X)for k,X in N)))
            fn=f'DPS201-B-Q-SURFACE-r48-s{s.numerator}-d{s.denominator}-t{t.numerator}-d{t.denominator}'
            S['physical']=verify((4,4,4),Qs,fn,[set(),set(),set()])
        tape=[emit(U,G)for U,G in zip(base,V,strict=True)]
        S['matched_linears']=sum(c for Q0,c in tape)+32
        if S['matched_linears']<201:
            T=[S0 for S0,c in tape]
            for a,U0 in zip(('L','R','Pt','P'),(*T,transpose(T[2])),strict=True):Path(fn+'-'+a+'.slp').write_text(fmt(U0))
        E.append(S);print(S,flush=True)
    Jstep.update(type='exact mixed rank-48 surface over Q (and char-zero extension), no new rank or cost record',source=[pfile,'DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json'],samples=E)
    Path('DPS48-TWO-PARAMETER-SURFACE-EXACT.json').write_text(json.dumps(Jstep,indent=2)+'\n')
if __name__=='__main__':main()
