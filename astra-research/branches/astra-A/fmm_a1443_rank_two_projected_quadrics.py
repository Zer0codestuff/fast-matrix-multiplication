"""Find quadratic constraints on rank≤2 after dividing by the span of all native rank-one slices."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fractions import Fraction as Q
from fmm_a1439_physical_core_secant_obstruction import det3
from fmm_a1237_portal_native_shears import add
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def mul(A,B):
    C={}
    for i,a in A.items():
        for j,b in B.items():add(C,{tuple(sorted(i+j)):a*b},1)
    return C
def main():
 H=next(a for a in json.loads(Path('FMM-A1431-physical-thirteen-packet-cores-result.json').read_text())if a['packet_count']==12)
 d=H['peeled_shape'];D=[[{}for j in range(d[2])]for i in range(d[1])];x=sp.symbols('x:14')
 for (i,j,k),v in H['peeled']:D[j][k][i]=Q(v)
 E={};I0=[]
 def reduce(W):
    R={};V=W.copy()
    for i,(A,H)in E.items():
        if (v:=V.get(i,0)):add(V,A,-v);add(R,H,v)
    return V,R
 for I,J in it.product(it.combinations(range(d[1]),3),it.combinations(range(d[2]),3)):
    P=det3(D,I,J)
    if not P:continue
    V,W=reduce(P)
    if not V:continue
    p=min(V);k=V[p];i=len(I0);I0.append((I,J));H={i:Q(1)};add(H,W,-1)
    E[p]=({t:c/k for t,c in V.items()},{j:c/k for j,c in H.items()})
 def sym(W):return sum(sp.Rational(v)*sp.prod(x[i]for i in p)for p,v in W.items())
 def save(W):
    V,R=reduce(W);assert not V
    return dict(polynomial=str(sym(W)),minors=[dict(rows=I0[i][0],cols=I0[i][1],coefficient=str(c))for i,c in R.items()])
 print('span',len(E),flush=True)
 yy=[{(2,):Q(-1),(3,):Q(1)},{(1,):Q(1),(7,):Q(1)},{(4,):Q(-1),(10,):Q(1)}]
 M=[mul(a,b)for i,a in enumerate(yy)for b in yy[i:]];L=[{(i,):Q(1)}for i in range(14)]
 Y=sp.symbols('y:3')
 C=[mul(yy[i],M[j])for i in range(3)for j in range(len(M))]
 P,ker=dependencies([reduce(A)[0]for A in C]);P0,K0=dependencies(C)
 P1=[];Q1=[];X0=[]
 for A in ker:
    W={}
    for j,c in A.items():add(W,C[j],c)
    if W:X0.append(W)
 _,a=dependencies(X0)
 dep={max(u) for u in a}
 for j in range(len(X0)):
    if j not in dep:P1.append(save(X0[j]))
 print('projected cubics',len(P1),[v['polynomial']for v in P1],flush=True)
 P2=[[reduce(mul(z,e))[0]for e in L]for z in M]
 checks=[[1 if i==j else 0 for i in range(6)]for j in range(6)]
 checks += [v for v in it.product((0,1,-1),repeat=6)if next((a for a in v if a),0)==1 and sum(bool(a)for a in v)>1]
 for v in checks:
    pp=[]
    for i in range(len(L)):
        W={}
        for j,c in enumerate(v):
            if c:add(W,P2[j][i],c)
        pp.append(W)
    _,d0=dependencies(pp)
    if not d0:continue
    A=sp.Matrix([[a.get(i,0)for i in range(14)]for a in d0])
    Q0={}
    for j,c in enumerate(v):
        if c:add(Q0,M[j],c)
    N=sp.Matrix.hstack(*A.nullspace());u=sp.symbols('z:'+str(N.cols))
    z=N*sp.Matrix(len(u),1,u)
    if sp.expand(sym(Q0).subs(dict(zip(x,z)),simultaneous=True)):continue
    print('projected quadric',sym(Q0),'multiply rank',len(d0),flush=True)
    U=[]
    for a0 in d0:
        q={(i,):c for i,c in a0.items()}
        U.append(save(mul(Q0,q)))
    Q1.append(dict(q=str(sym(Q0)),multiplier_basis=U))
    if len(Q1)>=4:break
 with Path('FMM-A1443-rank-two-projected-quadrics-result.json').open('x')as file:json.dump(dict(q1=Q1,cubic=P1),file,indent=2)
if __name__=='__main__':main()
