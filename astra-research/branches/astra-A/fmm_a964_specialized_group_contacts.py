"""Exact simultaneous GL group contacts, including between different shared axes."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import sympy as sp
import flint
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--offset',type=int,default=0)
p.add_argument('--limit',type=int,default=30);p.add_argument('--walk',type=int,default=25);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a952_all_affine_collision_parameters.py').read_text()
exec(s[s.index("s=Path('fmm_a878"):s.index('F0=json.load')])
def bt(P):return tuple(Q(str(x))for x in P)
def vec(P):return sp.Matrix(P).applyfunc(sp.Rational)
def prim(T):
    Z,c=zip(*(norm(w)for w in T));return tuple(Z)+(math.prod(c),)
def join(T,Z,S):
    return merge([t for i,t in enumerate(T)if i not in S]+Z)
class Group:
    def __init__(self,T,k,z,I):
        self.k=k;self.z=z;self.I=set(I);self.p=[i for i in range(3)if i!=k];u,v=self.p
        self.M=sum((sp.Rational(T[i][3])*vec(T[i][u])*vec(T[i][v]).T for i in I),
                 sp.zeros(len(T[I[0]][u]),len(T[I[0]][v])))
        L=self.M.columnspace();self.A=sp.Matrix.hstack(*L)
        C=self.A.gauss_jordan_solve(self.M)[0];self.B=C.T
        assert self.A*self.B.T==self.M
        self.maps={u:self.A,v:self.B}
        self.inv={}
        for i,Q0 in self.maps.items():
            R=Q0.T.rref()[1];self.inv[i]=(list(R),Q0[list(R),:].inv())
    def co(self,i,x):
        M=self.maps[i];R,Q0=self.inv[i];y=Q0*x[R,:]
        return y if M*y==x else None
    def material(self,M):
        L=M.columnspace()
        if not L:return []
        A=sp.Matrix.hstack(*L);B=A.gauss_jordan_solve(M)[0]
        V=[]
        for i in range(A.cols):
            t=[None]*3;t[self.k]=self.z;t[self.p[0]]=bt(A[:,i]);t[self.p[1]]=bt(B[i,:]);V.append(prim(t))
        return V
    def joint(self,x,y):
        a,b=self.p;u=self.co(a,x);v=self.co(b,y)
        if u is None or v is None or not any(u)or not any(v):return None
        c=(v.T*u)[0]
        if not c:return None
        M=self.M-x*y.T/c;Z=self.material(M);assert len(Z)+1==self.A.cols
        H=[None]*3;H[self.k]=self.z;H[a]=bt(x);H[b]=bt(y/c);return Z+[prim(H)]
    def one(self,k,x):
        v=self.co(k,x)
        if v is None or not any(v):return None
        j=next(i for i,z in enumerate(v)if z)
        y=self.maps[next(i for i in self.p if i!=k)][:,j]
        return self.joint(x,y)if k==self.p[0]else self.joint(y,x)
    def both(self,P):
        a,b=self.p;return self.joint(P[a],P[b])
def inter(X,Y):
    Q=X.row_join(-Y).nullspace()
    if not Q:return []
    A=sp.Matrix.hstack(*[X*v[:X.cols,:]for v in Q]);return A.columnspace()
def groups0(T):
    G=[]
    for k in range(3):
        W=collections.defaultdict(list)
        for i,t in enumerate(T):W[t[k]].append(i)
        for z,I in W.items():
            if len(I)>=2:G.append(Group(T,k,z,I))
    return G
def mix(T,G):
    for g,h in itertools.combinations(G,2):
        if g.I&h.I:continue
        if g.k==h.k:
            a,b=g.p;U=inter(g.maps[a],h.maps[a]);V=inter(g.maps[b],h.maps[b])
            if not U or not V:continue
            u0=U+[x+y for x,y in itertools.combinations(U,2)]
            v0=V+[x+y for x,y in itertools.combinations(V,2)]
            for u,v in itertools.product(u0,v0):
                Z=g.joint(u,v)
                if Z is None:continue
                W=h.joint(u,v)
                if W is not None:return join(T,Z+W,g.I|h.I)
        else:
            a,b=g.k,h.k
            Z=g.one(b,vec(h.z))
            if Z is not None:
                W=h.one(a,vec(g.z))
                if W is not None:return join(T,Z+W,g.I|h.I)
            for x,y in ((g,h),(h,g)):
                a,b=x.k,y.k;c=3-a-b
                U=inter(x.maps[c],y.maps[c])
                for u in U:
                    W=y.both({a:vec(x.z),c:u})
                    if W is None:continue
                    Z=x.one(c,u)
                    if Z is not None:return join(T,Z+W,x.I|y.I)
    return None
def lift(T,S,lab):
    Map=[]
    for k in 'uvw':
        A=sp.Matrix([F[k][i]for i in S]).T;B=sp.Matrix.hstack(*A.columnspace());J0=list(B.T.rref()[1])
        Map.append([[Q(str(x))for x in r]for r in (B*B[J0,:].inv()).tolist()])
    R=[]
    for u,v,w,c in T:
        t=[u,v,tuple(c*y for y in w)]
        R.append(tuple(tuple(sum(x*y for x,y in zip(row,t[k]))for row in W)for k,W in enumerate(Map)))
    K=set(S)
    W=[tuple(F[k][i]for k in 'uvw')for i in range(313)if i not in K]+R
    assert expand_phys(W)==truth
    file=f'FMM-A964-exact-Q-full-rank{len(W)}-{lab}.json'
    with Path(file).open('x')as f:json.dump(dict(n=F['n'],m=len(W),**{s:[[str(x)for x in v]for v in M]for s,M in zip('uvw',zip(*W))}),f,separators=(',',':'));f.write('\n')
    return file
E=json.load(open('FMM-A951-helper-moving-tangent-atlas-offset0.json'))
E0={tuple(t['helpers']):t['path']for t in E['results']if t['linear_exact']}
pole=json.load(open('FMM-A956-rational-curve-specializations-0.json'))['pole_tensors']
R=sorted({tuple(z['helpers'])for z in pole})
out=[];witness=None
for h in R:
    h=list(h)
    if time.monotonic()>deadline:break
    J=I+h;T=compact(J);T0=tuple(prim(t)for t in T);Y=expand(T0)
    pool=[T0];L=E0.get(tuple(h))
    if L:
        V=json.load(open(L));Q0=[list(sp.Matrix([F[k][i]for i in J]).rref()[1])for k in 'uvw']
        T1=[prim([[V[k][i][j]for j in Q0[m]]for m,k in enumerate('uvw')])for i in range(294,313)]
        assert expand(T1)==Y;pool.append(tuple(T1))
    for z in pole:
        if z['helpers']!=h or len(z['terms'])!=19:continue
        X=[tuple(tuple(Q(y)for y in v)for v in t[:3])+(Q(t[3]),)for t in z['terms']]
        assert expand(X)==Y;pool.append(tuple(X))
    seen=set();counts=collections.Counter();chosen=0
    while pool and chosen<a.walk and time.monotonic()<deadline:
        T=pool.pop(0);key=tuple(sorted(T))
        if key in seen:continue
        seen.add(key);counts['seeds']+=1;chosen+=1
        G=groups0(T);K=[]
        for g in G:
            if g.A.cols<len(g.I):
                Z=join(T,g.material(g.M),g.I)
                if len(Z)<19:
                    witness=lift(Z,J,'group-collapse');break
            for i,t in enumerate(T):
                if i in g.I:continue
                X={k:vec(t[k])for k in g.p}
                if t[g.k]!=g.z:
                    W=g.both(X)
                    if W is not None:
                        Z=join(T,W,g.I)
                        assert len(Z)<19 and expand(Z)==Y
                        witness=lift(Z,J,'single-group-contact');break
                for k,v in X.items():
                    if g.co(k,v) is not None:
                        counts['possible_single_contacts']+=1
                        K.append((g,k,v))
                if witness:break
            if witness:break
        if witness:break
        Z=mix(T,G)
        if Z is not None:
            assert len(Z)<19 and expand(Z)==Y
            witness=lift(Z,J,'joint-group-contact');break
        rng.shuffle(K)
        for g,k,v in K[:10]:
            U=g.one(k,v)
            if U is None:continue
            Z=join(T,U,g.I);counts['materialized_single_contacts']+=1
            if len(Z)<19:
                witness=lift(Z,J,'single-line-contact');break
            pool.append(Z)
        if witness:break
        pool=pool[:80]
    print(h,dict(counts),'witness',witness,flush=True)
    out.append(dict(helpers=h,stats=dict(counts)))
    if witness:break
with Path(f'FMM-A964-specialized-group-contacts-offset{a.offset}.json').open('x')as f:
    json.dump(dict(results=out,witness=witness),f,indent=2);f.write('\n')
print('TOTAL',len(out),'witness',witness,flush=True)
