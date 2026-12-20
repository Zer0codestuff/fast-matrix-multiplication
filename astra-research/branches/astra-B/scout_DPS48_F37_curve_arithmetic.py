"""One-parameter exact arithmetic on the four independent F37 rank-48 curves."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product,combinations
from math import gcd,lcm
from flint import fmpz_poly
import sys,time,json
from slp_tools import calc,prune,info,fmt,transpose,tensor_ok
from synth_DPS48_nonbaseline_two_driver import load
from projective_public import primitive
D=Path('../astra-F/rank48-public').resolve()
sys.path.insert(0,str(D))
from residual_public_rank16_ambient_support import ambient_curve
from residual_public_rank16_two_step import decode
from residual_public_rank16_verify_rational_curves import add,mul,quo,lcm as p_lcm,ev,evaluate
FILE='4x4x4_48_201'
base=load('201');ref=[calc(T)[1]for T in base];assert tensor_ok(ref[0],ref[1],calc(transpose(base[2]))[1])==[0,0,0]
def convert(A):
    return [A[0],A[1],[A[2][4*(i%4)+i//4]for i in range(16)]]
def signature(A):
    return tuple(primitive(v)[0]for v in A)
SIG={signature(X):i for i,X in enumerate(zip(*ref,strict=True))}
def cases():
    K=json.loads((D/(FILE+'_residual_8cube.json')).read_bytes())
    U=json.loads((D/(FILE+'_public_rank16_verified_rational_curves_20_reparam.json')).read_bytes())+json.loads((D/(FILE+'_public_rank16_verified_rational_curves_20.json')).read_bytes());seen=set()
    for J in U:
        di=tuple(J['direction'])
        if di in seen:continue
        seen.add(di);Z=ambient_curve(decode(J['curves']),K['ambient_integer_embeddings'])
        S=[None]*48;W=[None]*48
        for i,Q in zip(K['residual_ids'],Z,strict=True):
            S[i]=convert(Q)
        for i,Q in zip(K['frozen_ids'],K['frozen_tensor_factorization'],strict=True):
            S[i]=[[((F(v),)if F(v)else (),(F(1),))for v in f]for f in convert(Q)]
        for i,Q in enumerate(S):
            E=[[ev(a,F(0))/ev(b,F(0))for a,b in f]for f in Q]
            k=SIG[signature(E)]
            P=[]
            for j,f in enumerate(Q):
                h=next(h for h,v in enumerate(E[j])if v)
                c=ref[j][k][h]/E[j][h];assert all(c*x==y for x,y in zip(E[j],ref[j][k],strict=True))
                P.append(c)
            assert P[0]*P[1]*P[2]==1
            W[k]=[[([c*x for x in a],b)for a,b in f]for c,f in zip(P,Q,strict=True)]
        yield di,W

def poly(R):
    den=p_lcm((F(1),),(F(1),))
    for a,b in R:den=p_lcm(den,b)
    L=[mul(a,quo(den,b))for a,b in R]
    M=lcm(*(x.denominator for v in L for x in v))
    return [fmpz_poly([int(v*M)for v in a])for a in L]

def roots(P):
    return {F(-int(f[0]),int(f[1]))for f,k in P.factor()[1]if f.degree()==1}if P.degree()>0 else set()

def gcdroot(A,v):
    # projective equality A(t)//v via independent coefficient equations.
    j=next((j for j,x in enumerate(v)if x and A[j]),None)
    if j is None:return set()
    a=v[j];x=A[j];P=fmpz_poly([])
    for i,b in enumerate(v):
        if i==j:continue
        Q=a*A[i]-b*x
        if Q:P=P.gcd(Q)if P else Q
        if P and P.degree()==0:return set()
    return roots(P)

def dict_forms(S):
    U,Y=calc(S);D={}
    def ins(V):
        r,s=primitive(V)
        if s:D.setdefault(r,V)
    for v in U:ins(v)
    for u,v in combinations(U,2):
        ins(tuple(a+b for a,b in zip(u,v,strict=True)));ins(tuple(a-b for a,b in zip(u,v,strict=True)))
    return tuple(D)

def candidate_events(W):
    L=[dict_forms(S)for S in base];X=Counter();X[F(0)]+=1
    for j in range(3):
        for r in range(48):
            A=poly(W[r][j]);C={i for i,v in enumerate(A)if v}
            if all(len(a)<=1 and len(b)<=1 for a,b in W[r][j]):continue
            for i,k in combinations(sorted(C),2):
                for v in (-2,-1,1,2):X.update(roots(A[i]-v*A[k]))
            for V in L[j]:
                if any(v and i not in C for i,v in enumerate(V)):continue
                X.update(gcdroot(A,V))
    return X

def emit(T,goals):
    U,_=calc(T);nodes=list(T['nodes']);V=dict();P=dict();n=T['nin']
    def set0(w,j):
        q,s=primitive(w)
        if s:
            key=tuple(s*x for x in q)
            a=abs(s);c=1 if s>0 else -1;z=tuple(a*x for x in q)
            V.setdefault(z,(j,c));P.setdefault(q,[]).append((j,s))
    for j,w in enumerate(U):set0(w,j)
    def ray(w):
        q,s=primitive(w);z=tuple(abs(s)*x for x in q)
        if z in V:
            i,j=V[z];return i,F(j if s>0 else -j)
        return None
    def add(a,b):
        i,p=a;j,q=b;W=tuple(p*x+q*y for x,y in zip(U[i],U[j],strict=True));A=ray(W)
        if A:return A
        k=len(nodes);nodes.append(('add',a,b));U.append(W);set0(W,k);return k,F(1)
    def scale(p,b):
        q,x=b;s=p*x
        W=tuple(s*w for w in U[q]);A=ray(W)
        if A:return A
        assert abs(s)!=1
        z=len(nodes);nodes.append(('sca',q,abs(s)));Y=tuple(abs(s)*w for w in U[q]);U.append(Y);set0(Y,z)
        return z,F(1 if s>0 else -1)
    out=[None]*len(goals);rem=[]
    for i,W in enumerate(goals):
        A=ray(W)
        if A:out[i]=A
        else:rem.append(i)
    for i in rem:
        W=goals[i];A=ray(W)
        if A:out[i]=A;continue
        q,s=primitive(W)
        pairs=None
        for j,V0 in enumerate(U):
            for e in (-1,1):
                u=tuple(x-e*y for x,y in zip(W,V0,strict=True));v=ray(u)
                if v:pairs=((j,F(e)),v);break
            if pairs:break
        if pairs:out[i]=add(*pairs);continue
        if q in P:
            j,e=P[q][0];out[i]=scale(s/e,(j,F(1)));continue
        # Pick an old signal with a scaled sparse residual, using
        # exact singleton corrections and preserving existing taps.
        best=(None,None,None)
        for j,V0 in enumerate(U):
            Q={W[k]/v for k,v in enumerate(V0)if v and W[k]}
            for d in Q:
                S=[(k,w-d*v)for k,(w,v)in enumerate(zip(W,V0,strict=True))if w!=d*v]
                z=len(S)+sum(abs(s)!=1 for k,s in S)+int(abs(d)!=1)
                if best[0] is None or z<best[0]:best=(z,(j,d),S)
        _,(j,d),S=best
        g=(j,d)if abs(d)==1 else scale(d,(j,F(1)))
        for k,r in S:g=add(g,(k,r)if abs(r)==1 else scale(r,(k,F(1))))
        out[i]=g
    e=prune(dict(nin=n,nodes=nodes,outputs=out));assert calc(e)[1]==goals
    return e,sum(info(e).values())
def values(W,t):
    T=[tuple(ev(a,t)/ev(b,t)for a,b in V)for Q in W for V in Q]
    return [[T[3*r+j]for r in range(48)]for j in range(3)]
def run():
    U=[];t0=time.monotonic()
    for di,W in cases():
        C=candidate_events(W)
        for x in set(F(a,b)for b in range(1,9)for a in range(-10,11)):
            C[x]+=1
        R=[]
        for t,ct in sorted(C.items(),key=lambda z:(-z[1],max(abs(z[0].numerator),z[0].denominator)))[:70]:
            try:V=values(W,t)
            except ZeroDivisionError:continue
            assert all(all(any(v)for v in A)for A in V)
            if t==0:assert V==ref
            T=[emit(S,A)for S,A in zip(base,V,strict=True)];c=sum(v for U,v in T)+32
            R.append((c,str(t),ct));print(di,t,c,ct,flush=True)
            if c<201:
                Q=[U for U,v in T];assert tensor_ok(calc(Q[0])[1],calc(Q[1])[1],calc(transpose(Q[2]))[1])==[0,0,0]
                for n,G in zip(('L','R','Pt','P'),(*Q,transpose(Q[2])),strict=True):Path(f'DPS48-F37-CURVE-{len(U)}-{n}.slp').write_text(fmt(G))
        U.append(dict(direction=di,events=len(C),tested=len(R),best=sorted(R)[:12]))
        Path('DPS48-F37-CURVE-ARITHMETIC-SCOUT.json').write_text(json.dumps(U,indent=2)+'\n')
        print('best',min(R),'elapsed',time.monotonic()-t0,flush=True)
if __name__=='__main__':run()
