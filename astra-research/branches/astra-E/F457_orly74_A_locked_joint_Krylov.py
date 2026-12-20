"""Exact A9/C3 joint control scout, and fast certified noncommuting replay if available."""
from flint import fmpq as Q,fmpq_mat as M
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from F40_cross_group_rank_substitution import cols,rows,ys
from F205_multivariate_B_pencil_Krylov import closure
from random import Random
import json,sys
J=json.load(open('F456-ORLY74-A-LOCKED-AFFINE-CARRIER-KRYLOV.json'));V=json.load(open('F454-ORLY74-A-LOCKED-AFFINE-QUADRICS.json'));q,T=get(V['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=map(len,T[0]);f=lambda X:[[list(map(Q,v))for v in W]for W in X]
C0=f([U for t,U in zip(V['C_direction_labels'],V['C_directions'],strict=True)if t not in (0,1)]);assert len(C0)==3;A0=f(J['carriers'][int(sys.argv[1])]['directions']);h=len(A0)
P=matdyad(A,C);I=ys(P.transpose());K=sorted(set(range(a*c))-set(I));PD=rows(P,K);PI=rows(P,I).inv();B0=M(B)
F=[matdyad(U,C)for U in A0]+[matdyad(A,U)for U in C0]+[matdyad(U,V)for U in A0 for V in C0];W=[];E=[]
for X in F:
 L=PI*rows(X,I);W.append(L);E.append(rows(X,K)-PD*L)
eye=M(n,n,[int(i==j)for i in range(n)for j in range(n)]);zeros0=M(n,n);zeros1=M(len(K),n)
rng=Random(457);ok=0;bad=0;sing=0;last=None
for _ in range(30):
 x=[Q(rng.randrange(-3,4),rng.randrange(2,7))for i in A0];y=[Q(rng.randrange(-3,4),rng.randrange(2,7))for j in C0];X=x+y+[u*v for u in x for v in y]
 L=eye+sum((x*M0 for x,M0 in zip(X,W,strict=True)if x),zeros0)
 if not L.det():sing+=1;continue
 D=sum((x*M0 for x,M0 in zip(X,E,strict=True)if x),zeros1)
 if any((D*(L.inv()*B0)).entries()):bad+=1;last=[list(map(str,x)),list(map(str,y))];break
 else:ok+=1
K0=closure(B0,W,E)if not bad else None
out=dict(source=V['source'],carrier=int(sys.argv[1]),A_h=h,pilot_ok=ok,pilot_incompatible=bad,pilot_poles=sing,first_incompatible=last,fully_joint_exact=K0 is not None,common_invariant_dim=K0.ncols()if K0 is not None else None,C_shift_labels=[3,5,6],C_shifts=[[[str(w)for w in v]for v in U]for U in C0],A_directions=J['carriers'][int(sys.argv[1])]['directions'])
print({k:v if k not in ('C_shifts','A_directions')else len(v)for k,v in out.items()},flush=True);open(f'F457-ORLY74-A-LOCKED-JOINT-CONTROLS-carrier{sys.argv[1]}.json','w').write(json.dumps(out,separators=(',',':'))+'\n')
