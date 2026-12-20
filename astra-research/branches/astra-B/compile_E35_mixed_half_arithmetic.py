"""Same-compiler arithmetic comparison for one/two half plus thin E35."""
import gzip,json,sys,time
from pathlib import Path
from fractions import Fraction as F
from itertools import product,permutations,combinations
from random import Random
from e12_circuit import N
from evaluate_mod_fmm import clone,live
from complete_fmm_crop import rows
from install_E51_column_aggregate import load,read
from itertools import product,permutations,combinations
from sympy import Matrix
from E35_even_gauge_control_materialize import basis
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace,drops
from compile_E35_punctured_band_cost import substitute

def sparse(U):return [tuple((i,F(t))for i,t in enumerate(V)if t)for V in U.tolist()]
def compile0(d,m,h):
    n=2*d+1;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));S=tuple(S);V=tuple(range(1,m+1));assert m<=d-2
    def a0(Q,k,x):return Matrix([[dict(Q[x]).get(i,0)for i in range(S[k])]])
    R=[Matrix.vstack(*(a0(P,k,i)+a0(P,k,d+1+i)for i in V))for k in range(3)]
    def cw(k):
        return Matrix.vstack(*(a0(Q,k,(d+1)*c+i)for i in V for c in (0,1)))if (k-1)%3<h else Matrix.vstack(*(a0(Q,k,i)-a0(Q,k,d+1+i)for i in V))
    C=[cw(k)for k in range(3)];K=set(range(m));J=[set(range(2*m))if (k-1)%3<h else set(range(m,2*m))for k in range(3)]
    assert all((U*W.T).rank()==(m if (k-1)%3<h else 0)for k,(U,W)in enumerate(zip(R,C)))
    GG=[basis(U,W,K,Z)for U,W,Z in zip(R,C,J,strict=True)];H0=[T.inv().T for T in GG];G,H=list(map(sparse,GG)),list(map(sparse,H0))
    M=[{a*S[(k+1)%3]+b for a in K for b in J[(k+1)%3]}for k in range(3)]
    tags=tuple(t for _,A in trace(raw_module(n,False),d)for t in A)
    old=drops(d,(0,),True)
    J0=set()
    for a in range(h):
        J0.update(('edge',(i,j),3*(k//3)+(k-a)%3)for i,j in permutations(V,2)for k in (1,5,6,9))
        J0.update(('vert',(i,),3*(k//3)+(k-a)%3)for i in V for k in (0,1,3,4))
    assert len(J0-old)==4*h*m*(m-1)+(4 if h==1 else 6)*m-2*h
    old|=J0;cut=set()
    for Z in combinations(V,3):
      for W in (Z,Z[::-1]):
        cut.update(('cube',W,b)for b in (0,1));cut.update(('tri',W[k:]+W[:k],b)for k,b in product(range(3),(0,1)))
    E=[(('edge',(i,j),6+(8-a)%3),('edge',(i,j),(0-a)%3))for i,j in permutations(V,2)for a in range(3)if (a+1)%3>=h]
    assert len({g for P0 in E for g in P0})==2*(3-h)*m*(m-1)and not any(g in old|cut for W in E for g in W)
    keep=[g for g in tags if g not in old|cut|{q[1] for q in E}]
    return S,V,M,GG,G,H,Fill,tags,old,cut,keep,E

def prepare(d,m,h):
    S,V,M,GG,G,H,Fill,tags,old,cut,K,E=compile0(d,m,h);P,Q=rebase(2*d+1)
    T0=[];RT=[];MT=[]
    for k in range(3):
        j=(k+1)%3
        X=[tuple((a*S[j]+b,x*y)for a,x in G[k][i]for b,y in H[j][r]if a*S[j]+b not in M[k])for i,r in product(range(S[k]),range(S[j]))]
        T,O,Y=build_map(2*d+1,k,S,Fill,P,Q,True,True,set(),tuned=True,fused=False,gamma_anchor=(2,3),metadata_K=V,linear_metadata=True)
        T,O=substitute(T,[*O,*Y.values()],S[k]*S[j],X)
        T0.append(T);RT.append(dict(zip(tags,(N(T,i)for i in O[:len(tags)]))));MT.append(dict(zip(Y,(N(T,i)for i in O[len(tags):]))))
    return S,V,M,tags,old,cut,K,E,T0,RT,MT

def native_even_tape(T,X,n,mode):
    from compile_E35_odd_steiner import construct,ROOT
    M=construct.read_lita(ROOT/'.local/ref/lita.py');P,Q=construct.basis(n//2)
    U=tuple(tuple((i,int(v))for i,v in enumerate(R)if v)for R in P)
    V=tuple(tuple((i,int(v))for i,v in enumerate(R)if v)for R in Q)
    H=tuple(tuple(sum(c*X[i*n+j] for i,c in R)for j in range(n))for R in U)
    Y=tuple(sum(c*R[j]for j,c in W)for R in H for W in V)
    class W:
        def __init__(self,C0,d=1,*,node=None):
            self.v={i:F(c,d)for i,c in C0.items()if c}
            self.x=sum(c*Y[i]for i,c in self.v.items()) if node is None else node
        @staticmethod
        def sum(L):
            v={};x=T.zero
            for A in L:
                x+=A.x
                for i,c in A.v.items():v[i]=v.get(i,0)+c
            return W(v,node=x)
        def __bool__(self):return bool(self.v)
        def __neg__(self):return self*-1
        def __add__(self,B):return self if B==0 else W.sum((self,B))
        __radd__=__add__
        def __sub__(self,B):return self+-B
        def __mul__(self,r):return W({i:c*r for i,c in self.v.items()},node=r*self.x)
        __rmul__=__mul__
        def __truediv__(self,r):return self*F(1,r)
    M._Form=W;l=M._Lift(n);Z=[]
    for f in (M._triangles,M._ordinary_edges,M._boundary_edges,M._center):
        Z.extend(A[mode].x for A in f(l))
    assert len(Z)==M.lita_rank(n)
    return Z

def programs(d,m,h,D,bulk,native=False,optimized=True):
    S,V,M,tags,old,cut,K,E,T,RT,MT=D
    O=[[],[],[]]
    def y(a,k,i,j):return MT[a][k,i,j]
    def pd(a,k,i,j):
        if i==j:return T[a].zero
        return MT[a][6-k,i,j] if optimized else (y(a,0,i,j)+y(a,k,i,j))
    summary={}
    if optimized and bulk:
        for a,k,i in product(range(3),(1,2),V):
            summary[a,k,i,'out']=sum(pd(a,k,i,j)for j in V if i!=j)
            summary[a,k,i,'in']=sum(pd(a,k,j,i)for j in V if i!=j)
    def out(a,k,i,j):return summary[a,k,j,'out']-pd(a,k,j,i)
    def inc(a,k,i,j):return summary[a,k,i,'in']-pd(a,k,j,i)
    E0={};E1={t[1] for t in E}
    def add(Z):
        for a,w in enumerate(Z):O[a].append(w.x)
    if bulk:
        path,=Path.cwd().glob(f'{m}x{m}x{m}_m*_Q_B-CSTAR-CANONICAL-DIAGONAL-INNER-PROJECTION.txt.gz')
        with gzip.open(path,'rt')as f:S0,n0=load(f);U=list(map(read,f));assert len(U)==n0 and S0==(m,m,m)
        for k in (1,):
            X=[tuple(pd(a,k,i,j)for i,j in product(V,repeat=2))for a in range(3)]
            if native:
                Y=[native_even_tape(t,x,m,a)for a,(t,x)in enumerate(zip(T,X))]
                for Z in zip(*Y,strict=True):add(Z)
            else:
                for w,Q in U:
                    Z=[sum(v*W[j]for j,v in q)for W,q in zip(X,Q)];Z[1]*=w;add(Z)
    else:
        for A in combinations(V,3):
            for W in (A,A[::-1]):
                cb=RT[1]['cube',W,0]
                z=[RT[0]['cube',W,1],RT[1]['cube',W,1]-cb,RT[2]['cube',W,1]];add(z)
                for k,s in product(range(3),(0,1)):
                    P0=('tri',W[k:]+W[:k],s);add([RT[0][P0],RT[1][P0]+cb,RT[2][P0]])
    for i,j in permutations(V,2):
      N0=tuple(k for k in V if k!=i and k!=j)
      attach=next(a for a in range(3)if (a+2)%3>=h)
      for a in range(3):
        b,c=(a+1)%3,(a+2)%3
        U,Y=[T[k].zero for k in range(3)],[T[k].zero for k in range(3)]
        P0,P1=pd(a,2,i,j),pd(b,2,i,j);D0,D1=pd(a,1,i,j),pd(b,1,i,j)
        if bulk:
            if a>=h and b>=h:
                U[a],U[b]=P0,P1;U[c]=out(c,1,i,j)if optimized else sum(pd(c,1,j,k)for k in N0);add(U)
            if c>=h:
                Y[a],Y[b]=D0,D1;Y[c]=inc(c,2,i,j)if optimized else sum(pd(c,2,k,i)for k in N0)
                if a==attach:Y[c]+=len(N0)*pd(c,1,i,j)
                add(Y)
        if b<h:continue
        g0,g1=(('edge',(i,j),6+(8-a)%3),('edge',(i,j),(0-a)%3))
        E0[g0]=U0=[RT[k][g0]for k in range(3)];U0[c]-=RT[c][g1]
        if bulk:U0[c]+=(out(c,2,i,j)+inc(c,1,i,j))if optimized else sum(-(y(c,1,j,k)+y(c,3,j,k)+y(c,2,k,i)+y(c,3,k,i))for k in N0)
    for g in K:
        if g in E0:
            add(E0[g])
        else:add([RT[k][g]for k in range(3)])
    # Algebraic zero detection uses common exact sparse rows on both
    # programs; no modular cancellations are used for gate counts.
    keep=set(range(len(O[0])))
    for a in range(3):
        r=rows(T[a]);keep={j for j in keep if r(O[a][j])}
    K0=sorted(keep);Q=[tuple(W[j]for j in K0)for W in O]
    ns=[];act=[]
    for a,(U,W) in enumerate(zip(T,Q)):
        V0,c=live(U,W);col=sum(1<=i<=U.n for i in V0)
        z=dict(add_sub=c['A']+(len(K0)-col if a==2 else 0),nonunit=c['S'],raw_gate_additions=c['A'],active_free_inputs=col)
        z['linear']=z['add_sub']+z['nonunit'];ns.append(z);act.append(V0)
    return dict(bulk=bulk,structured_inner=native,linear_moments=optimized and bulk,products=len(K0),linear=sum(x['linear']for x in ns),stages=ns),Q

def check(S,M,T,O,p,seed):
    rr=Random(seed);maps=[clone(a,b,p)for a,b in zip(T,O,strict=True)];A,B,C=[tuple(0 if i in M[k]else rr.randrange(p)for i in range(S[k]*S[(k+1)%3]))for k in range(3)]
    AA,BB,CC=[o.evaluate(v,w)for (o,w),v in zip(maps,(A,B,C))]
    out=sum(a*b*c for a,b,c in zip(AA,BB,CC,strict=True))%p
    ref=sum(A[i*S[1]+j]*B[j*S[2]+k]*C[k*S[0]+i]for i,j,k in product(*map(range,S)))%p
    assert out==ref,(out,ref,p)
    return out

def run(d,m,h):
    sec=time.monotonic();D=prepare(d,m,h);S,V,M,*_=D;T=D[8];assert len(T)==3
    P=[]
    for k,v in ((False,False),(True,True)):
        z,Q=programs(d,m,h,D,k,v);z['checks']=[(p,check(S,M,T,Q,p,1024+i))for i,p in enumerate((65521,65519,65497))]
        P.append(z);print(z,flush=True)
    J=dict(shape=S,m=m,mask_counts=list(map(len,M)),stages=P,scope='same source gauge and literal masks, same structural/pinned block circuit convention; exact zero filter, signed adds and nonunit scales, output transposition ledger; no elapsed-time speedup claim',seconds=time.monotonic()-sec)
    Path(f'B-E35-MIXED-HALF{h}-ARITHMETIC-COMPILER-d{d}-m{m}-native-even-moments.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
