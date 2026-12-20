"""Exact F37+B partial projector surfaces with fixed enlarged idempotents."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product
import json,time,sys
from flint import fmpq,fmpq_poly,fmpq_mat
from scout_DPS48_mixed_intertwiner import load
from synth_DPS48_projector_contexts import L
from replay_DPS48_fixed_leg_linear_lead import fq
from construct_DPS48_two_parameter_surface import mat,vec,outpair
from scout_DPS48_F37_curve_arithmetic import ref,base,values,emit
from construct_DPS48_partial_projector_curve import trace,term,sig
from reconstruct_DPS48_full_tangent import get_data,froze
from slp_tools import calc,transpose,tensor_ok
from install_E51_column_aggregate import normalize
from E35_odd_triangle_star_potential_materialize import verify

def qq(c):return F(int(c.numerator),int(c.denominator))
def lcm(U,V):return U*V//U.gcd(V)
def expansion(W,L,P,Q):
    # Three rational factor collections are cleared leg-by-leg and globally.
    X=[[[ (fq(a),fq(b))for a,b in R]for R in T]for T in W]
    dl=fmpq_poly([1]);T=[]
    for r,U in enumerate(X):
        N=[];dr=fmpq_poly([1])
        for V in U:
            d=fmpq_poly([1])
            for a,b in V:
                if a:d=lcm(d,b)
            dr=dr*d
            N.append([a*(d//b)if a else a for a,b in V])
        dl=lcm(dl,dr);T.append((dr,N))
    A={};M={}
    for r,(dr,V)in enumerate(T):
        a,b,c=V;W=dl//dr
        for i,j,k in product(*[[i for i,f in enumerate(Z)if f]for Z in V]):
            dx=a[i]*b[j]*c[k]*W
            z=(i,j,k);A[z]=A.get(z,fmpq_poly())+dx
            if r in L:M[z]=M.get(z,fmpq_poly())+dx
    target={(4*i+j,4*j+k,4*i+k)for i,j,k in product(range(4),repeat=3)}
    assert all(A.get(ij,fmpq_poly())==(dl if ij in target else fmpq_poly())for ij in product(range(16),repeat=3))
    n=max(q.degree()for q in M.values());err=Counter()
    for c,k in product(range(16),range(n+1)):
        H=fmpq_mat([[M.get((a,b,c),fmpq_poly())[k]for b in range(16)]for a in range(16)])
        P0=P*H;P1=H*Q.transpose();P2=P0*Q.transpose()
        err[k]+=sum(P0[i,j]!=P1[i,j] or P0[i,j]!=P2[i,j]for i,j in product(range(16),repeat=2))
    return dict(degree=n,denominator_degree=dl.degree(),checked=2*16**3*(n+1),commutator_errors=dict(err))
def sig0(V):return sig([(z,T)for T,z in (term(T)for T in trace(list(zip(*V,strict=True))))])
def main():
    H=json.loads(Path('DPS48-F37-MOVING-PARTIAL-OPERATOR-SCOUT.json').read_bytes());U=H[0]['chosen']
    assert all(V['chosen']==U for V in H)
    P,Q=[mat([[F(v)/2 for v in U0[16*i:16*i+16]]for i in range(16)])for U0 in U]
    assert P*P==P and Q*Q==Q
    I=fmpq_mat(16,16)
    for i in range(16):I[i,i]=1
    out=[]
    for name,W in load():
        E=expansion(W,L,P,Q);good=not any(E['commutator_errors'].values());E.update(name=name,projectors_compatible=good);out.append(E);print(E,flush=True)
        if not good or name[:2]!=('F37',3):continue
        X=[]
        for s,t in ((F(2,7),F(2)),(F(1,3),F(-1)),(F(-1,4),F(1,2))):
            Y=values(W,s);a={r for r,V in enumerate(zip(*Y,strict=True))if term(V)!=term(tuple(V0[r]for V0 in ref))}
            for j,M in enumerate((P,Q)):
                e=(1/t if j==0 else t)-1
                G=I+M*fmpq(e.numerator,e.denominator)
                Y[j]=[tuple(vec(G*mat([[v]for v in R])))if r in L else R for r,R in enumerate(Y[j])]
            assert tensor_ok(Y[0],Y[1],list(zip(*Y[2],strict=True)))==[0,0,0]
            Qs=[]
            for X0,Y0,Z0 in zip(*Y,strict=True):
                V=[X0,Y0,[Z0[4*(i%4)+i//4]for i in range(16)]]
                N=[normalize({i:x for i,x in enumerate(v)if x})for v in V]
                Qs.append((N[0][0]*N[1][0]*N[2][0],tuple(tuple(X)for k,X in N)))
            X.append(dict(s=str(s),t=str(t),trace_minus_one=sig0(Y)['-1'],physical=verify((4,4,4),Qs,f'DPS201-B-Q-F37SURFACE-r48-s{s.numerator}-d{s.denominator}-t{t.numerator}-d{t.denominator}',[set(),set(),set()])))
        E['samples']=X
    Path('DPS48-F37-PROJECTOR-SURFACE-EXACT.json').write_text(json.dumps(dict(projector_ranks=[P.rank(),Q.rank()],source='last F37 plus enlarged B projectors',projectors=[[[str(M[i,j])for j in range(16)]for i in range(16)]for M in (P,Q)],curves=out),indent=2)+'\n')
if __name__=='__main__':main()
