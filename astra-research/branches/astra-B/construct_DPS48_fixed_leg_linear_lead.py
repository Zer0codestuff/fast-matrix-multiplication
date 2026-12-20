"""Find rational ambient DPS curves with one fixed leg and another linear."""
from itertools import product
from pathlib import Path
from fractions import Fraction as F
from flint import nmod_mat,fmpq_mat
import sys,time,json
from reconstruct_DPS48_full_tangent import get_data,froze

p=65521
def fm(x):return x.numerator*pow(x.denominator,-1,p)%p
def ff(x):return F(int(x.numerator),int(x.denominator))
def target(a,b,c,scale):
    Q=[[0]*16 for _ in range(256)]
    for i,j,k in product(range(4),repeat=3):
        v=(4*i+j,4*j+k,4*i+k);Q[16*v[a]+v[c]][v[b]]=scale**3
    return Q
def blocks(U,C):
    return [[u[i]*v[j]for u,v in zip(U,C,strict=True)]for i,j in product(range(16),repeat=2)]
def add(X,Y,t):return [[a+t*b for a,b in zip(u,v,strict=True)]for u,v in zip(X,Y,strict=True)]
def mat(X):
    from flint import fmpq
    return fmpq_mat([[fmpq(v.numerator,v.denominator)if isinstance(v,F)else v for v in U]for U in X])
def recover(M,N,B,V0):
    R,k=nmod_mat([[fm(F(v))for v in U]for U in zip(*M,strict=True)],p).rref()
    assert k==48
    co=[next(j for j in range(256)if R[i,j])for i in range(k)]
    Q=mat([M[i]for i in co]);R=mat([N[i]for i in co]);K=Q.inv()*R;K=-K
    # Geometric series times characteristic denominator; last padded terms vanish by Cayley-Hamilton.
    g=K.charpoly();f=[g[48-i]for i in range(49)];U=[mat(V0)]
    while len(f)>1 and not f[-1]:f.pop()
    for _ in range(48):U.append(K*U[-1])
    T=[]
    for i in range(49):
        Z=fmpq_mat(48,16)
        for j in range(min(i,len(f)-1)+1):
            if f[j]:Z+=U[i-j]*f[j]
        T.append(Z)
    assert T[-1]==fmpq_mat(48,16)
    while len(T)>1 and T[-1]==fmpq_mat(48,16):T.pop()
    Q,R=mat(M),mat(N);B=mat(B)
    for i in range(max(len(f),len(T)+1)):
        Z=fmpq_mat(256,16)
        if i<len(T):Z+=Q*T[i]
        if 0<i<=len(T):Z+=R*T[i-1]
        if i<len(f):Z-=B*f[i]
        if Z!=fmpq_mat(256,16):return None
    return dict(denominator=[str(ff(v))for v in f],nume=[[[str(ff(T[k][i,j]))for k in range(len(T))]for j in range(16)]for i in range(48)],degree=(len(T)-1,len(f)-1))
def run(name):
    F0,D=get_data(name);J=json.loads(Path(f'DPS48-FULL-TANGENT-{name}-EXACT-QUOTIENT.json').read_bytes());L=json.loads(Path('DPS48-FIXED-LEG-PARTIAL-STABILIZERS.json').read_bytes());K=[]
    for X in J['vectors']:
        v=[0]*2304
        for i,x in X:v[i]=int(x)
        K.append(v)
    fr=froze(F0);U=[];tm=time.monotonic()
    for k,H in enumerate(L):
        c=H['lock'];changed=H['terms'];z=[int(v)for v in H['coords']];G=[sum(x*v for x,v in zip(z,A,strict=True))for A in zip(*K,strict=True)]
        W=[[G[(a*48+r)*16:(a*48+r)*16+16]for r in range(48)]for a in range(3)]
        V=[[list(map(F,R))for R in Q]for Q in F0];S=[]
        for r in range(48):
            i=next(i for i,v in enumerate(V[c][r])if v);z=F(W[c][r][i],V[c][r][i]);assert all(w==z*v for w,v in zip(W[c][r],V[c][r],strict=True));S.append(z)
        for a,b in (((c+1)%3,(c+2)%3),((c+2)%3,(c+1)%3)):
            T=target(a,b,c,D);M=blocks(V[a],V[c]);Mo=[[fm(F(v))for v in R]for R in M];Vt=[1,2,-1]
            for gauge in (None,*range(-2,16)):
                F1=[]
                for r in range(48):
                    v=list(map(F,W[a][r]));z=V[a][r]
                    if gauge==-2:v=[x+S[r]*y for x,y in zip(v,z,strict=True)]
                    if isinstance(gauge,int)and gauge>=0 and z[gauge]:
                        q=-v[gauge]/z[gauge];v=[x+q*y for x,y in zip(v,z,strict=True)]
                    F1.append(v)
                N=blocks(F1,V[c]);No=[[fm(F(v))for v in R]for R in N]
                # Exact modular obstruction scout; never lift on a failed rank test.
                R=[nmod_mat([[(a+t*b)%p for a,b in zip(X,Y,strict=True)]+U0 for X,Y,U0 in zip(Mo,No,T,strict=True)],p).rank()for t in Vt]
                if max(R)>48:continue
                Q=recover(M,N,T,V[b])
                if Q is None:continue
                E=dict(ray=k,fixed_phase=c,linear_phase=a,recovered_phase=b,gauge=gauge,modular_ranks=R,rational_solution=Q,linear_direction=[[str(v)for v in W]for W in F1])
                U.append(E);print('FOUND',k,c,a,gauge,R,Q['degree'],time.monotonic()-tm,flush=True)
                break
        print('done ray',k,'found',len(U),'elapsed',time.monotonic()-tm,flush=True)
        Path(f'DPS48-FIXED-LEG-LINEAR-LEAD-{name}.json').write_text(json.dumps(U,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1]if len(sys.argv)>1 else '201')
