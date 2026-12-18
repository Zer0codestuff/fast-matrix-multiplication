"""Finite-field execution of the proven structural FMM circuits after localization."""
from fractions import Fraction as F
from collections import Counter
import json,sys,math,random
from pathlib import Path
from e12_circuit import circuit,Tape,N,weighted_adjoint

class ModTape(Tape):
    def __init__(self,n,p):super().__init__(n);self.p=p
    def val(self,s):
        x=F(s);p=self.p
        assert x.denominator%p
        return (x.numerator*pow(x.denominator,-1,p))%p
    def scale(self,a,s):
        p=self.p;v=a.x;t=self.val(s)
        if not v or not t:return self.zero
        if t==1:return a
        if t==p-1:return -a
        if abs(v)>self.n:
            h=self.code[abs(v)]
            if h[0]=='S':return self.scale(N(self,h[1] if v>0 else -h[1]),t*h[2])
        if v<0:v=-v;t=(-t)%p
        return self.intern(('S',v,min(t,p-t)),1 if t<=p//2 else -1)
    def evaluate(self,v,out):
        a=[0,*v];p=self.p
        def v(i):return a[i] if i>=0 else -a[-i]
        for k,x,y in self.code[self.n+1:]:a.append((v(x)+v(y) if k=='A' else v(x)*y)%p)
        return [v(i)%p for i in out]

def clone(T,out,p):
    A=ModTape(T.n,p);L=[A.zero,*[A.atom(i) for i in range(A.n)]]
    def t(i):return L[i] if i>=0 else -L[-i]
    for k,i,j in T.code[T.n+1:]:L.append(t(i)+t(j) if k=='A' else t(i)*j)
    return A,[t(i).x for i in out]
def live(T,out):
    need=set(map(abs,out));cnt=Counter()
    for i in range(len(T.code)-1,T.n,-1):
        if i not in need:continue
        k,a,b=T.code[i];need.add(abs(a));cnt[k]+=1
        if k=='A':need.add(abs(b))
    return need,cnt
def verify(d=13,v='e20',p=5):
    assert p>3 and all(p%q for q in range(2,math.isqrt(p)+1))
    assert d%p not in ({0,1,2,4} if v=='homogeneous' else {0,1,2})
    if v=='e20':
        shape,T,out,W,syn,front=circuit(d,variant=v)
    else:
        from c26_circuit import compile
        shape,T,out,W,syn,front=compile(d,v,integral=True)
    A,b,c=shape;r=len(W)
    O,oo,_=weighted_adjoint(T[2],out[2],W,syn,front,F(d-2));Q=[clone(T[0],out[0],p),clone(T[1],out[1],p),clone(O,oo,p)]
    # If specialization made a source form visibly zero, fold it out of the
    # adjoint too. We do not use fingerprints to claim additional rank drops.
    S0=[i for i in range(r) if Q[0][1][i] and Q[1][1][i]]
    T0,N0=Q[-1];Y=ModTape(r,p);mask=set(S0);V=[Y.zero,*[(Y.atom(i) if i in mask else Y.zero) for i in range(r)]]
    def h(i):return V[i] if i>=0 else -V[-i]
    for k,i,j in T0.code[T0.n+1:]:V.append(h(i)+h(j) if k=='A' else h(i)*j)
    NN=[h(i).x for i in N0];active={i-1 for i in live(Y,NN)[0] if 1<=i<=r};assert active<=mask
    L=[(M,[q if i in active else 0 for i,q in enumerate(N)]) for M,N in Q[:2]]+[(Y,NN)]
    counts=[dict(A=r['A'],S=r['S']) for _,r in (live(t,o) for t,o in L)]
    rng=random.Random(63126+d+p)
    for _ in range(3):
        v=[[rng.randrange(p) for j in range(t.n)] for t,o in L[:2]]
        a1,b1=[t.evaluate(y,o) for (t,o),y in zip(L,v)]
        M=[a*b%p for a,b in zip(a1,b1,strict=True)];Z=Y.evaluate(M,NN)
        ref=[sum(v[0][i*b+j]*v[1][j*c+k] for j in range(b))%p for k in range(c) for i in range(A)]
        assert Z==ref
    data=dict(d=d,p=p,variant=v if isinstance(v,str) else None,shape=shape,proven_rank_upper=r,products_live=len(active),
              linear=sum(sum(x.values()) for x in counts),counts=counts,dense_outputs=3*A*c)
    # The matrix samples above are deliberately not persisted.
    return data
if __name__=='__main__':
    d=int(sys.argv[1]);variant=sys.argv[2];p=int(sys.argv[3])
    D=verify(d,variant,p);D['variant']=variant
    Path(f'FMM-FIELD-{p}-{variant}-d{d}.json').write_text(json.dumps(D,indent=2)+'\n');print(D,flush=True)
