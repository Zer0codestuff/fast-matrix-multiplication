"""Test whether verified DPS201 curves support cross-chart partial isotopies."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from flint import fmpq,fmpq_poly,nmod_mat,fmpq_mat
from scout_DPS48_F37_curve_arithmetic import ref,cases,values
from replay_DPS48_fixed_leg_linear_lead import fq,rat
from reconstruct_DPS48_full_tangent import get_data
from scout_DPS48_partial_stabilizer import solve
from audit_DPS48_partial_intertwiner_algebra import basis
from construct_DPS48_partial_projector_curve import term
import json,time,sys

p=65521
def fm(x):return int(x.numerator)*pow(int(x.denominator),-1,p)%p
def fq0(x):return fmpq(x.numerator,x.denominator)
def mat(V):return fmpq_mat([[fq0(F(v))for v in R]for R in V])
def fp(V):return nmod_mat([[fm(v)for v in R]for R in V],p)
def load():
    for k,(di,W) in enumerate(cases()):yield ('F37',k,di),W
    L=json.loads(Path('DPS48-FIXED-LEG-LINEAR-LEAD-201.json').read_bytes());F0,D=get_data('201')
    for row in L:
        a,b,c=row['linear_phase'],row['recovered_phase'],row['fixed_phase'];S=row['rational_solution'];g=fq(S['denominator'])
        Z0=row['linear_direction'];W=[]
        for r in range(48):
            Q=[]
            for j in range(3):
                if j==a:Q.append([rat(fq((u,F(v))),fq((D,)))for u,v in zip(F0[a][r],Z0[r],strict=True)])
                elif j==b:Q.append([rat(fq(f),g*D)for f in S['nume'][r]])
                else:Q.append([rat(fq((v,)),fq((D,)))for v in F0[c][r]])
            W.append(Q)
        assert values(W,F(0))==ref
        yield ('linear',row['ray'],row['linear_phase'],row['fixed_phase']),W

def flat(V,L,i,j):
    k=3-i-j
    U=mat([V[i][r]for r in L]).transpose();W=mat([V[j][r]for r in L])
    return [U*mat([[V[k][r][h]if m==n else 0 for n in range(len(L))]for m,r in enumerate(L)])*W for h in range(16)]

def alg(V,L,i,j):
    k=3-i-j
    U,M=basis([[fq0(F(v))for v in V[i][r]]for r in L]);W,N=basis([[fq0(F(v))for v in V[j][r]]for r in L])
    a=len(U);b=len(W);X=[];M=fp(M.tolist());N=fp(N.tolist())
    for h in range(16):
        Q=M.transpose()*fp([[V[k][r][h] if u==v else 0 for v in range(len(L))]for u,r in enumerate(L)])*N
        for s,t in product(range(a),range(b)):
            H=[0]*(a*a+b*b)
            for u in range(a):H[s*a+u]=int(Q[u,t])
            for u in range(b):H[a*a+t*b+u]=-int(Q[s,u])
            X.append(H)
    return (a,b),a*a+b*b-nmod_mat(X,p).rank()

def main():
    H=json.loads(Path('DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json').read_bytes())
    L=H['partial_slots'];K=[r for r in range(48)if r not in L];P,Q=[mat([[F(v)for v in R]for R in M])for M in H['projectors']];Z=fmpq_mat(16,16)
    out=[];t0=time.monotonic();B=[term(R) for R in zip(*ref,strict=True)]
    for name,W in load():
        for t in (F(2,7),F(1,3),F(-1,4)):
            try:V=values(W,t)
            except ZeroDivisionError:continue
            ts=[i for i,R in enumerate(zip(*V,strict=True))if term(R)!=B[i]]
            masks=[L,K,ts,sorted(set(range(48))-set(ts))]
            cert=[]
            for X in masks:
                A=flat(V,X,0,1)
                err=[sum(bool(D[i,j])for i,j in product(range(16),repeat=2))for D in (P*S-S*Q.transpose()for S in A)]
                al={}
                for i,j in ((0,1),(1,2),(0,2)):al[str((i,j))]=alg(V,X,i,j)
                cert.append(dict(slots=X,commutator_errors=sum(err),algebras=al))
            item=dict(curve=name,t=str(t),subset=cert)
            print(name,t,[(len(q['slots']),q['commutator_errors'],q['algebras'])for q in cert],time.monotonic()-t0,flush=True)
            out.append(item)
            Path('DPS48-MIXED-INTERTWINER-SCOUT.json').write_text(json.dumps(out,indent=2)+'\n')
            if len(sys.argv)>1 and sys.argv[1]=='quick':break
if __name__=='__main__':main()
