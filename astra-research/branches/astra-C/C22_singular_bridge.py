"""Match a rank-one removal from a singular 5-term pencil to an outside product."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json,sys
import numpy as np
import sympy as sp
from C22_pair_optimize import BASE,wire_read
from lita_exact_block_rank import dense,chart,normalize,add,write
from lita_triangle_bridge import tensor
from C22_pencil_fallback import run_pencil,spM
from lita_pencil4 import chart_mat
from lita_pencil3 import lift
from C22_all_pencil5 import project,echelon,residual

def run(tag):
    info=json.loads((BASE/f'C-FMM-24-all-pencil5-{tag}.json').read_text());f=BASE/info['input'];shape,D=wire_read(f)
    R=[project(D,a,9,14703+a) for a in range(3)];ct=Counter();logs=[];dead=set();new=[]
    for node in info['shortlist']:
        a=node['axis'];b,c=(a+1)%3,(a+2)%3;I=node['ids'];T=[(D[i][0],D[i][1+a],D[i][1+b],D[i][1+c]) for i in I]
        if dead.intersection(I):continue
        t,B=chart_mat(None,T);assert list(map(len,B))==[2,4,4]
        U,V=[echelon(R[ax][I]) for ax in (b,c)];assert len(U)==len(V)==4
        M,NN=map(spM,t);lmb=sp.Symbol('lambda');H=M+lmb*NN;adj=None
        Q=(~residual(R[b],U).any(axis=1))&(~residual(R[c],V).any(axis=1));J=np.flatnonzero(Q)
        for j0 in J:
            j=int(j0)
            if j in I or j in dead:continue
            row=D[j];S=[chart([dense(r[1+ax]) for r in [D[k] for k in I]+[row]]) for ax in (a,b,c)]
            lens=[len(x) for x,y in S];ct[f'projected-{tuple(lens)}']+=1
            if lens!=[3,4,4]:continue
            # Coefficients in exactly the same greedy basis as chart_mat.
            A,Bc=[sp.Matrix([sp.Rational(v.get(k,0)) for k in range(4)]) for E,Ls in S[1:] for v in [Ls[-1]]];
            if adj is None:adj=H.adjugate().applyfunc(sp.factor)
            P=sp.Poly((Bc.T*adj*A)[0],lmb);rational=sp.polys.polytools.ground_roots(P)
            ct[f'rankone-adj-det-{P.degree()}-rational-root-count-{sum(rational.values())}']+=1
            logs.append(dict(axis=a,pencil=I,outside=j,adj=str(P.as_expr()),roots=[(str(x),n) for x,n in rational.items()]))
            if P.is_zero or sum(rational.values())!=P.degree():continue
            q0,q1=row[1+b],row[1+c];m=None
            for u in [(F(1),F(z)) for z in range(-4,5)]+[(F(0),F(1))]:
                k,factor=lift(B[0],u)
                trial=T+[(factor,k,q0,q1)]
                # Run specialized exact diagonalization even on six input edges;
                # return only four output components, verified by run_pencil.
                X,r0,st=run_pencil(trial);ct[f'perturb-{st}']+=1
                if X is not None:
                    m=(factor,k,X);break
            if m is None:continue
            factor,k,X=m
            # T + factor*k⊗q0⊗q1 was replaced by four, then subtract that
            # adjustment directly in the free factor of outside term j.
            d={z:v*row[0] for z,v in dense(row[a+1]).items()};add(d,dense(k),-factor);d,wd=normalize(d);
            if wd:X.append((wd,d,q0,q1))
            old=T+[(row[0],row[1+a],q0,q1)];assert tensor(old)==tensor(X)
            dead.update((*I,j));logs[-1]['success']=True;
            for w,x,y,z in X:
                R0=[None,None,None];R0[a],R0[b],R0[c]=x,y,z;new.append((w,*R0))
            print('SUCCESS',logs[-1],len(X),flush=True);break
    out=dict(input=f.name,counts=dict(ct),witnesses=logs)
    if dead:
        D0=[t for i,t in enumerate(D) if i not in dead]+new;out['output']=f'22x28x28_m{len(D0)}_C22_singular_bridge_Q.txt.gz';write(BASE/out['output'],shape,D0)
    (BASE/'C-FMM-25-singular-bridge.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)

if __name__=='__main__':run(sys.argv[1])
