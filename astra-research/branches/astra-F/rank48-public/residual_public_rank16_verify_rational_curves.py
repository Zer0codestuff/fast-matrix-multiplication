#!/usr/bin/env python3
'''Padé-recover chart curves, verify cleared-denominator tensor identities on Q[t], and scan exact specializations.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import sys,json,time,math
D=Path(__file__).resolve().parent

def trim(A):
    n=len(A)
    while n and not A[n-1]:n-=1
    return tuple(A[:n])
def add(a,b):
    z=[F(0)]*max(len(a),len(b))
    for i,x in enumerate(a):z[i]+=x
    for i,x in enumerate(b):z[i]+=x
    return trim(z)
def mul(a,b):
    if not a or not b:return ()
    z=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:z[i+j]+=x*y
    return trim(z)
def div(a,b):
    assert b
    a=list(a);q=[F(0)]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        n=len(a)-len(b);x=a[-1]/b[-1];q[n]=x
        for i,v in enumerate(b):a[n+i]-=x*v
        while a and not a[-1]:a.pop()
    return trim(q),tuple(a)
def gcd(a,b):
    while b:a,b=b,div(a,b)[1]
    return tuple(x/a[-1] for x in a) if a else ()
def quo(a,b):
    x,r=div(a,b);assert not r
    return x
def lcm(a,b):
    q=mul(quo(a,gcd(a,b)),b);assert q and q[0]
    return tuple(x/q[0] for x in q)
def rat(S,p,q):
    if not any(S):return (), (F(1),)
    J=[[S[n-i] if n-i>=0 else F(0) for i in range(1,q+1)]+[-S[n]] for n in range(p+1,len(S))]
    piv=[];k=0
    for i in range(q):
        a=next((j for j in range(k,len(J)) if J[j][i]),None)
        if a is None:continue
        J[k],J[a]=J[a],J[k];v=J[k][i];J[k]=[x/v for x in J[k]]
        for h in range(len(J)):
            if h!=k and J[h][i]:v=J[h][i];J[h]=[x-v*y for x,y in zip(J[h],J[k])]
        piv.append(i);k+=1
    if any(v[-1] for v in J[k:]):return None
    D0=[F(1)]+[F(0)]*q
    for j,i in enumerate(piv):D0[i+1]=J[j][-1]
    d=trim(D0);D0=mul(S,d);a=trim(D0[:p+1]);assert not any(D0[p+1:len(S)])
    g=gcd(a,d);a=quo(a,g);d=quo(d,g);v=d[0]
    return tuple(x/v for x in a),tuple(x/v for x in d)

def verify(Z,T):
    nums=[];dens=[]
    for t in Z:
        Y=[];d=(F(1),)
        for f in t:
            k=(F(1),)
            for a,b in f:k=lcm(k,b)
            Y.append([mul(a,quo(k,b)) for a,b in f]);d=mul(d,k)
        nums.append(Y);dens.append(d)
    D0=(F(1),)
    for q in dens:D0=lcm(D0,q)
    co=[quo(D0,k) for k in dens]
    for i,j,k in product(range(8),repeat=3):
        v=()
        for (a,b,c),d in zip(nums,co):
            v=add(v,mul(mul(a[i],b[j]),mul(c[k],d)))
        s=T[(i*8+j)*8+k]
        if v!=trim(tuple(s*x for x in D0)):return False,len(D0)-1
    return True,len(D0)-1

def ev(a,x):
    y=F(0)
    for v in reversed(a):y=y*x+v
    return y

def ord_t(p,x):
    if not p:return None,F(0)
    d=0
    while not (v:=ev(p,x)):
        p,r=div(p,(-x,F(1)));assert not r;d+=1
    return d,v

def prim(V):
    d=math.lcm(*(x.denominator for x in V));W=[int(x*d) for x in V];g=math.gcd(*W);assert g
    return [x//g for x in W],F(g,d)

def evaluate(Z,x):
    Y=[]
    for t in Z:
        Q=F(1);W=[];val=0
        for f in t:
            F0=[]
            for a,b in f:
                if not a:F0.append((None,F(0)));continue
                rb=ev(b,x);ra=ev(a,x)
                if rb and ra:F0.append((0,ra/rb));continue
                na,va=ord_t(a,x);nb,vb=ord_t(b,x);F0.append((na-nb,va/vb))
            r=min((i for i,v in F0 if i is not None and v),default=None)
            if r is None:val=1;break
            P,q=prim([v if i==r else F(0) for i,v in F0]);val+=r;Q*=q;W.append(P)
        if val<0:return None
        if not val:Y.append([str(Q),W])
    return Y

def score(W):
    Ds=[F(q).denominator for q,_ in W];V=[(d&-d).bit_length()-1 for d in Ds]
    return (len(W),sum(x>0 for x in V),max(V,default=0),sum(V),sum(d>1 for d in Ds),sum(x!=0 for q,T in W for v in T for x in v),max(Ds,default=1))

def main(n,o,suffix=""):
    J=json.loads((D/(n+'_public_rank16_formal_curves_'+str(o)+suffix+'.json')).read_text());T=list(map(F,json.loads((D/(n+'_residual_8cube.json')).read_text())['residual']))
    out=[];t0=time.monotonic()
    for t in J['directions']:
        V=[[F(x) for x in f] for f in t['series']];S=list(zip(*V));pos=None
        for p,q in ((2,2),(4,4),(6,6),(8,8)):
            if p+q>o:continue
            R=[rat(x,p,q) for x in S];count=sum(v is not None for v in R)
            print('direction',t['direction'],'parameter',t.get('parameter'),'Pade',p,q,'coordinate fits',count,flush=True)
            if count!=384:continue
            Z=[[[R[24*j+8*m+k] for k in range(8)] for m in range(3)] for j in range(16)]
            eq,d=verify(Z,T);print('full polynomial identity',eq,'degree common denominator',d,'elapsed',round(time.monotonic()-t0,1),flush=True)
            if eq:pos=Z;break
        if pos is None:continue
        U=[F(0),F(1),F(-1)]+[F(a,b) for a,b in product(range(-36,37),range(1,17)) if a and math.gcd(a,b)==1 and abs(a)!=b]
        best=None;xs=[]
        for x in U:
            Y=evaluate(pos,x)
            if Y is None:continue
            s=score(Y)
            if best is None or s<best:
                print('exact specialization',str(x),'score',s,flush=True);best=s;xs=[(str(x),s,Y)]
        assert best is not None
        for x,s,Y in xs:
            G=[(F(q),tuple(A)) for q,A in Y]
            assert [sum(q*A[i]*B[j]*C[k] for q,(A,B,C) in G) for i,j,k in product(range(8),repeat=3)]==T
        out.append({'direction':t['direction'],'parameter':t.get('parameter'),'best':xs,'curves':[[[[[str(x) for x in v] for v in f] for f in R] for R in V] for V in pos]})
    (D/(n+'_public_rank16_verified_rational_curves_'+str(o)+suffix+'.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',int(sys.argv[2]) if len(sys.argv)>2 else 16,sys.argv[3] if len(sys.argv)>3 else '')
