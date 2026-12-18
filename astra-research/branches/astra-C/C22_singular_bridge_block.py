"""Transfer a rank-one slice through a disjoint external common-factor block."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
import json,sys
import numpy as np
import sympy as sp
from C22_pair_optimize import BASE,wire_read
from lita_exact_block_rank import dense,chart,normalize,add,write,block
from lita_triangle_bridge import tensor
from C22_pencil_fallback import run_pencil,spM
from lita_pencil4 import chart_mat
from lita_pencil3 import lift
from C22_all_pencil5 import project,echelon,residual,parallel

def asF(t):return F(int(t.numerator),int(t.denominator))

def coords(L,E):
    B,S=chart([dense(r) for r in L+E]);n=len(chart([dense(r) for r in L])[0]);assert n==4
    X=sp.Matrix([[sp.Rational(S[len(L)+k].get(j,0)) for k in range(len(E))] for j in range(len(B))]);
    return X[:n,:],X[n:,:].nullspace()

def candidates(Z):
    yield from Z
    for i in range(len(Z)):
        for j in range(i):
            yield Z[i]+Z[j]
            yield Z[i]-Z[j]

def run(tag):
    info=json.loads((BASE/f'C-FMM-24-all-pencil5-{tag}.json').read_text());f=BASE/info['input'];shape,D=wire_read(f)
    R=[project(D,a,11,17382+a) for a in range(3)];ct=Counter();logs=[];dead=set();new=[]
    G=[]
    for ax in range(3):
        gg=defaultdict(list)
        for i,r in enumerate(D):gg[r[1+ax]].append(i)
        G.append([Q for Q in gg.values() if len(Q)>1])
    for node in info['shortlist']:
        a=node['axis'];b,c=(a+1)%3,(a+2)%3;I=node['ids'];T=[(D[i][0],D[i][1+a],D[i][1+b],D[i][1+c]) for i in I]
        if dead.intersection(I):continue
        t,B=chart_mat(None,T);assert list(map(len,B))==[2,4,4]
        H,J=[echelon(R[ax][I]) for ax in (b,c)];assert len(H)==len(J)==4
        M,NN=map(spM,t);lmb=sp.Symbol('lambda');K=M+lmb*NN;adj=None
        Q,W=residual(R[b],H),residual(R[c],J);done=False
        for E0 in G[a]:
            E=[j for j in E0 if j not in I and j not in dead];m=len(E)
            if m<2:continue
            if len(echelon(Q[E]))>=m or len(echelon(W[E]))>=m:continue
            ct['supports_projected']+=1
            h0,N0=coords([x[2] for x in T],[D[j][b+1] for j in E]);h1,N1=coords([x[3] for x in T],[D[j][c+1] for j in E]);
            if not N0 or not N1:continue
            ct['supports_exact']+=1
            U=sp.diag(*[1/sp.Rational(D[j][0]) for j in E]);
            if not any((y.T*U*x)[0] for x in N0 for y in N1):ct['external_inverse_pairing_zero']+=1;continue
            if adj is None:adj=K.adjugate().applyfunc(sp.factor)
            ext=D[E[0]][a+1];axes=[(D[j][0],D[j][a+1],D[j][b+1],D[j][c+1]) for j in E];
            for x,y in product(candidates(N0),candidates(N1)):
                coeff=(y.T*U*x)[0]
                if not coeff:continue
                P=sp.Poly(((h1*y).T*adj*(h0*x))[0],lmb);rational=sp.polys.polytools.ground_roots(P)
                ct[f'det-{P.degree()}-rational-{sum(rational.values())}']+=1
                logs.append(dict(axis=a,pencil=I,outside=E,adj=str(P.as_expr()),roots=[(str(x),n) for x,n in rational.items()],x=list(map(str,x)),y=list(map(str,y))))
                if P.is_zero or sum(rational.values())!=P.degree():continue
                q0,w0=lift(B[1],list(map(asF,h0*x)));q1,w1=lift(B[2],list(map(asF,h1*y)));assert w0 and w1
                delta=w0*w1/asF(coeff);A=axes+ [(-delta,ext,q0,q1)];Y=block(A,0)
                assert len(Y)==len(E)-1,(len(A),len(Y));assert tensor(A)==tensor(Y)
                for u in [(F(1),F(z)) for z in range(-4,5)]+[(F(0),F(1))]:
                    k,factor=lift(B[0],u)
                    X,r0,st=run_pencil(T+[(factor,k,q0,q1)]);ct[f'perturb-{st}']+=1
                    if X is None:continue
                    d={z:v*delta for z,v in dense(ext).items()};add(d,dense(k),-factor);d,wd=normalize(d)
                    X+=Y+([(wd,d,q0,q1)] if wd else []);assert tensor(T+axes)==tensor(X)
                    dead.update((*I,*E));logs[-1]['success']=True;
                    for w,x,y,z in X:
                        R0=[None,None,None];R0[a],R0[b],R0[c]=x,y,z;new.append((w,*R0))
                    print('SUCCESS',logs[-1],len(X),flush=True);done=True;break
                if done:break
            if done:break
    out=dict(input=f.name,counts=dict(ct),witnesses=logs)
    if dead:
        D0=[t for i,t in enumerate(D) if i not in dead]+new;out['output']=f'22x28x28_m{len(D0)}_C22_singular_bridge_block_Q.txt.gz';write(BASE/out['output'],shape,D0)
    (BASE/'C-FMM-25-singular-bridge-block.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='witnesses' else len(v) for k,v in out.items()},flush=True)

if __name__=='__main__':run(sys.argv[1])
