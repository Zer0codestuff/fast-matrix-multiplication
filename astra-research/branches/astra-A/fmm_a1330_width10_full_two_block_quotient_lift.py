"""Non-rowwise GL2 coupling of exact rank-six quotient, lifted to full width-nine candidate."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json
import sympy as sp
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1329_width10_paired_frame_lift import setup
def s0(A,B,C,D,E):
    return sp.Matrix([[A,0,B,0],[0,A+B-C,0,C],[D,D,0,0],[0,E,0,0]])
def grid():
    Y=[Q(0),Q(1),Q(-1),Q(2),Q(-2),Q(1,2),Q(-1,2),Q(1,3),Q(2,3)]
    F=set()
    for A,C in it.product(Y,repeat=2):F.add((A,1-A,C,Q(0),Q(0)))
    for A,E in it.product(Y,repeat=2):F.add((A,1-A,Q(0),Q(0),E))
    for D,E in it.product(Y,repeat=2):F.add((Q(1),Q(0),Q(0),D,E))
    return sorted(F)
def canonical(M):
    r,T,G,Z,F,W=setup(M)
    if r!=6:return
    PR=sp.eye(4)[:,[2,3,0,1]]
    Y=[F*V[3:,3:]*PR for V in Z]
    va=[V[0,0]for V in Y];vb=[V[0,2]for V in Y];vc=[V[1,3]for V in Y]
    w=next(i for i,v in enumerate(va)if v)
    a=-Y[w][0,1]/va[w]
    E=next(i for i,v in enumerate(vb)if not vc[i] and v)
    b=(Y[E][1,1]-a*va[E])/vb[E]
    P=sp.eye(4);P[0,1]=1;P[1,1]=1/a;P[2,2]=b/a;P[3,2]=b/a;P[3,3]=b/a
    FP=sp.diag(sp.eye(3),F);PP=sp.diag(sp.eye(3),PR*P)
    V=[FP*A*PP for A in Z];O=[x[3:,3:]for x in V]
    for Z0 in O:
        assert Z0==s0(Z0[0,0],Z0[0,2],Z0[1,3],Z0[2,0],Z0[3,1])
    return T,G,FP,PP,V,O
def fh(T):
    return {i*36+j:Q(T[i,j])for i in range(T.rows)for j in range(T.cols)if T[i,j]}
def sparse(V):
    return {i:Q(v)for i,v in enumerate(V)if v}
def factors(A,B,C,D,E):
    V=(sp.Matrix([[A,0,B,0]]),sp.Matrix([[0,1-C,0,C]]))
    U=(sp.Matrix([1,0,D,0]),sp.Matrix([0,1,D,E]))
    N=[(sp.Matrix([1,0,0,0]),sp.Matrix([[1,0,-1,0]])),
       (sp.Matrix([0,1,0,0]),sp.Matrix([[0,-1,0,1]])),
       (sp.Matrix([0,0,1,0]),sp.Matrix([[1,1,0,0]])),
       (sp.Matrix([0,0,0,1]),sp.Matrix([[0,1,0,0]]))]
    assert U[0]*V[0]+U[1]*V[1]==s0(A,B,C,D,E)
    return [*N,(U[0],V[0]),(U[1],V[1])]
def find(M):
    T,G,FP,PP,V,O=canonical(M)
    I=[]
    for j in range(3):
        v={i:Q(Q0[j,j])for i,Q0 in enumerate(V)if Q0[j,j]}
        W={36*i+k:Q(Q0[j,3+k])for i,Q0 in enumerate(V)for k in range(4)if Q0[j,3+k]}
        I.append((v,W))
    C=co.Counter()
    for args in grid():
        D=factors(*args)
        Z=[fh(u*v)for u,v in D]
        U=[coordinate_target(Z,fh(Q0))for Q0 in O]
        assert all(w is not None for w in U)
        A=[{i:R[k]for i,R in enumerate(U)if k in R}for k in range(6)]
        R=[outer(c,sparse(v))for c,(u,v)in zip(A,D)]
        W=[]
        for c,V0 in I:
            Z0=coordinate_target(R+[outer(c,{k:Q(1)})for k in range(4)],V0)
            W.append(Z0)
        C['compatible_'+str(sum(z is not None for z in W))]+=1
        if not all(z is not None for z in W):continue
        L=[]
        for i,((u,v),c) in enumerate(zip(D,A)):
            A0=sp.Matrix([*[sp.Rational(z.get(i,0))for z in W],*list(u)])
            B0=sp.Matrix([[0,0,0,*list(v)]])
            L.append((c,G*FP.inv()*A0,B0*PP.inv()*G.inv()*T))
        for j,(c,V0) in enumerate(I):
            A0=sp.eye(7)[:,j];B0=sp.zeros(1,7);B0[0,j]=1
            for k in range(4):B0[0,3+k]=sp.Rational(W[j].get(6+k,0))
            L.append((c,G*FP.inv()*A0,B0*PP.inv()*G.inv()*T))
        for i,B0 in enumerate(M):
            assert B0==sum((sp.Rational(c.get(i,0))*u*v for c,u,v in L),sp.zeros(7))
        return L,C,args
    return None,C,None
def main():
    H=next(E for E in json.loads(Path('FMM-A1320-one-plus-core-flattten-bounds.json').read_text())if E['index']==59)
    X={tuple(k):Q(v)for k,v in H['compact_tensor']}
    h=0;a,b=1,2
    M=[sp.zeros(7)for _ in range(7)]
    for t,c in X.items():M[t[h]][t[a],t[b]]=sp.Rational(c)
    V,C,P=find(M);print('grid',len(grid()),dict(C),'rank9',bool(V),flush=True)
    if V:
        D=dict(found=True,mode=h,terms=len(V),parameter=list(map(str,P)),factors=[[[[i,str(x)]for i,x in c.items()],[[i,str(x)]for i,x in enumerate(u)if x],[[i,str(x)]for i,x in enumerate(v)if x]]for c,u,v in V])
        with Path('FMM-A1330-width10-exact-9-compact.json').open('x')as file:json.dump(D,file)
    with Path('FMM-A1330-width10-two-block-quotient-lift-result.json').open('x')as file:json.dump(dict(counts=C,found=bool(V)),file)
if __name__=='__main__':main()
