"""Audit E20 pair maps at huge d by formal coefficient equality patterns and p'-orbits.

No concrete d-by-d matrices are allocated. All p'-orbit multiplicities are exact.
"""
from functools import lru_cache,cache
from collections import defaultdict
from itertools import product
from math import prod
from pathlib import Path
import json,time,sys,hashlib
import numpy as np
from flint import nmod_mat

MASK=(1<<64)-1
class Group:
 def __init__(self,lengths,marks,p):
    self.L=(tuple(lengths),) if isinstance(lengths[0],int) else tuple(map(tuple,lengths))
    self.stop=6+marks;self.p=p
    assert all(max(t)<p for t in self.L)
    self.mark=tuple(range(6,self.stop));self.base=[]
    self.end=self.stop
    for t in self.L:
        self.base.append(self.end);self.end+=prod(t)
    self.tail=self.base[1:]+[self.end]
 @cache
 def digits(self,i):
    g=next(j for j,(a,b) in enumerate(zip(self.base,self.tail)) if a<=i<b)
    a=i-self.base[g];q=[]
    for n in reversed(self.L[g]):q.append(a%n);a//=n
    assert a==0;return (g,*reversed(q))
 def reify(self,D):
    g,*D=D;a=0
    for s,i in zip(self.L[g],D,strict=True):a=a*s+i
    return self.base[g]+a
 @lru_cache(350000)
 def orbit(self,seq):
    M={};out=[]
    for i in seq:
        if i<self.stop:out.append(i);continue
        X=self.digits(i);Y=[X[0]]
        for j,x in enumerate(X[1:],1):
            seen=M.setdefault(X[:j],{});Y.append(seen.setdefault(x,len(seen)))
        out.append(self.reify(Y))
    n=prod(self.L[a[0]][len(a)-1]-j for a,W in M.items() for j in range(len(W)))
    return tuple(out),n
 @cache
 def unused(self,seen):
    known=tuple(self.digits(i) for i in seen if i>=self.stop);out=[(i,1) for i in self.mark if i not in seen]
    def walk(prefix,has):
        g=prefix[0];j=len(prefix)
        if j==len(self.L[g])+1:return
        kids={x[j] for x in has};m=self.L[g][j-1]
        for x in sorted(kids):walk((*prefix,x),tuple(t for t in has if t[j]==x))
        if len(kids)<m:
            x=next(i for i in range(m) if i not in kids)
            out.append((self.reify((*prefix,x,*([0]*(len(self.L[g])-j)))),(m-len(kids))*prod(self.L[g][j:])))
    for g,t in enumerate(self.L):walk((g,),tuple(x for x in known if x[0]==g))
    return tuple(out)

 @cache
 def actives(self,n):
    if n==0:return ((),)
    return tuple(V+(x,) for V in self.actives(n-1) for x,w in self.unused(tuple(sorted(V))))
 @cache
 def joint(self,active,u,v):
    """Assignments of unused equality labels of two forms, modulo stabilizer."""
    p=self.p;A=set(active);out=[]
    def side(n,old,cur,weight,callback):
        if len(cur)==n:callback(cur,weight);return
        held=A.union(old).union(cur)
        for t in old:
            if t not in cur:side(n,old,cur+(t,),weight,callback)
        for t,w in self.unused(tuple(sorted(held))):
            side(n,old,cur+(t,),weight*w%p,callback)
    side(u,(),(),1,lambda U,n0:side(v,U,(),n0,lambda V,n1:out.append((U,V,n1))))
    return out

def generic(R):
 k,V,b=R;return k,tuple(V),b

def build(J,d_ref,p,blocks,marks,which):
    B=Group(blocks,marks,p);d=B.end
    assert d%p==d_ref%p
    q=J['forms'];N=0;C=[]
    for k,F in q:
        k,V,b=generic(k);n=len({i for i in V if i>=6});seen=set()
        for labels in B.actives(n):
            W=tuple((labels[i-6] if i>=6 else i) for i in V)
            if k=='triangle_cube':
                Q=[B.orbit(W[i:]+W[:i]) for i in range(3)]
                u,size=min(Q);s=sum(i==u for i,w in Q);assert size%s==0;coef=size//s
            else:u,coef=B.orbit(W)
            if u in seen:continue
            seen.add(u);C.append(((k,u,b),F,coef));N+=coef
    want=(8*d**3+36*d*d-110*d)//3
    assert N==want,(N,want,d)
    C.sort(key=lambda t:t[0])
    print('compiled abstract columns',len(C),'full rank target',N,'d',d,'p',p,flush=True)
    t0=time.monotonic();n=len(C);height=n+320;A=np.zeros((height,n),dtype=np.int8 if p<128 else np.int64)
    r,s=(which+1)%3,(which+2)%3
    @lru_cache(550000)
    def row(seq):
        Z,sz=B.orbit(seq)
        return Z,pow(sz,-1,p)
    @lru_cache(None)
    def mixer(key):
        cc=key[:4];rr=key[4:]
        enc=tuple(c+2*r for c,r in zip(cc,rr,strict=True))
        if d<128:h=sum(v*256**j for j,v in enumerate(enc))
        else:
            h=0x9E3779B97F4A7C15
            for v in enc:
                h^=v+0x9E3779B97F4A7C15;h=((h^(h>>30))*0xBF58476D1CE4E5B9)&MASK
                h=((h^(h>>27))*0x94D049BB133111EB)&MASK;h^=h>>31
        g=(h+0x9E3779B97F4A7C15)&MASK
        g=((g^(g>>30))*0xBF58476D1CE4E5B9)&MASK;g=((g^(g>>27))*0x94D049BB133111EB)&MASK;g^=g>>31
        return g%height,((g>>21)%(p-1))+1,((g>>10)^g)%height,((g>>33)%(p-1))+1
    @lru_cache(64)
    def column(i):
        (k,V,b),F,coef=C[i]
        act=tuple(dict.fromkeys(v for v in V if v>=6));g0=6+len(act);H=defaultdict(int)
        def n_unknown(u,v):return max(0,u-g0+1,v-g0+1)
        def c0(a,X):return a if a<6 else act[a-6] if a<g0 else X[a-g0]
        for (c,a,e,b),w in F[r]:
            nr=n_unknown(a,b)
            for (f,u,g,v),z in F[s]:
                ns=n_unknown(u,v);coeff=w*z*coef
                for X,Y,l in B.joint(act,nr,ns):
                    R,W=row((c0(a,X),c0(b,X),c0(u,Y),c0(v,Y)))
                    h=(c,e,f,g,*R);H[h]=(H[h]+coeff*l*W)%p
        return {k:v for k,v in H.items() if v}
    for i in range(n):
        for h,a in column(i).items():
            u,v,u2,t=mixer(h);A[u,i]=(int(A[u,i])+v*a)%p;A[u2,i]=(int(A[u2,i])+t*a)%p
        if i%500==0:print('nested columns',which,i,n,round(time.monotonic()-t0,1),flush=True)
    R0=nmod_mat(A.tolist(),p);h=R0.rank();print('nested explicit sketch rank',d,p,which,h,n,flush=True);D=dict(d=d,p=p,marks=marks,imprimitive_levels=blocks,mode=which,columns=n,sketched_rank=h,full_columns=N,
          d_coeff_reference=d_ref,orbit_evaluation='direct stabilizer multiplicity and p-prime orbit division',sketch_sha256=hashlib.sha256(A.tobytes()).hexdigest())
    if h<n:
        X,n0=R0.nullspace();verified=[]
        start_null=time.monotonic();tested=0
        for j in range(min(n0,8)):
            if tested and time.monotonic()-start_null>30:break
            tested+=1;S=defaultdict(int)
            for i in range(n):
                b=int(X[i,j])
                if b:
                    for k,v in column(i).items():S[k]=(S[k]+b*v)%p
            if not any(S.values()):verified.append({str(C[i][0]):int(X[i,j]) for i in range(n) if int(X[i,j])})
        D.update(sketch_nullity=n0,tested_nulls=tested,verified_relations=verified)
    D['seconds']=round(time.monotonic()-t0,2);print({k:v if k!='verified_relations' else len(v) for k,v in D.items()},flush=True);return D
def forest(d,m,p):
    n=d-6-m;F=[];j=0
    while n:
        n,q=divmod(n,p-1)
        if q:F.append((q,)+((p-1,)*j))
        j+=1
    return tuple(F)

def smooth_forest(d,m,p):
    from heapq import heappop,heappush
    n=d-6-m;F=forest(d,m,p);A={1:(1,)};work=[1]
    while work:
        k=heappop(work);q=A[k] if k>1 else ()
        for u in range(2,p):
            x=k*u
            if x>n:continue
            cand=tuple(sorted(q+(u,),reverse=True))
            if x not in A:A[x]=cand;heappush(work,x)
            elif (len(cand),cand)<(len(A[x]),A[x]):A[x]=cand
    if n in A:return (A[n],)
    def score(F):
        z=len(F);L=[sum(j>1 for j in w) for w in F]
        pairs=sum(L)+z*(z-1)
        triples=sum(3*l*(l-1)//2+sum(a>2 for a in w) for l,w in zip(L,F))+3*(z-1)*sum(L)+z*(z-1)*(z-2)
        return triples+3*pairs+12*z
    choices=[F]
    for a in A:
        b=n-a
        if a<=b and b in A:choices.append((A[a],A[b]))
    return min(choices,key=score)


if __name__=='__main__':
    d_ref,p,marks=map(int,sys.argv[1:4]);spec=sys.argv[4]
    auto=spec.startswith('auto');sm=spec.startswith('smooth')
    blocks=smooth_forest(int(spec[6:]),marks,p) if sm else forest(int(spec[4:]),marks,p) if auto else tuple(map(int,spec.split(',')))
    suffix=spec if auto or sm else '-'.join(map(str,blocks));modes=[int(x) for x in sys.argv[5:]] or [0,1,2]
    J=json.loads(Path(f'E20-ORBIT-COEFFICIENTS-d{d_ref}-p{p}.json').read_text());D=[]
    for j in modes:
        D.append(build(J,d_ref,p,blocks,marks,j))
        Path('E20-NESTED-ORBIT-d'+str(D[0]['d'])+f'-p{p}-m{marks}-'+suffix+'.json').write_text(json.dumps(D,indent=2)+'\n')
        if D[-1].get('verified_relations'):break
