"""One/two-flip exact search for a rank-7 return from D's all-pole-one local rank 8."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import combinations
from functools import lru_cache
import contextlib,io,json,math,random,sys
import sympy as sp
with contextlib.redirect_stdout(io.StringIO()):
 import packet_287_270_construct as X
 from packet_external_lines import span,decompose
from invariant_gauge import val3
D=Path(__file__).resolve().parent
bases=[];spaces=[]
for ax in range(3):
    K,I=span([f[ax] for w,f in X.final])
    B=[X.final[i][1][ax] for i in I]
    spaces.append(span(B)[0]);bases.append(B)
def coords(f,ax):
    d=decompose(f,spaces[ax]);assert d is not None
    return tuple(Q(d.get(i,'0')) for i in range(len(bases[ax])))
def primitive(v):
    den=math.lcm(*(a.denominator for a in v))
    z=[int(a*den) for a in v];g=math.gcd(*z)
    if not g:return Q(0),tuple(z)
    if next(a for a in z if a)<0:g=-g
    return Q(g,den),tuple(a//g for a in z)
def normalize(w,fs):
    ff=[]
    for f in fs:
        a,b=primitive(f);w*=a;ff.append(b)
    return (w,*ff)
C=tuple(sorted(normalize(w,[coords(f,i) for i,f in enumerate(F)]) for w,F in X.final))
def lines(T):
    n=len(T)
    for i,j in combinations(range(n),2):
        for k in range(3):
            if T[i][k+1]==T[j][k+1]:
                for a,b in ((i,j),(j,i)):yield (a,b,k)
def V(a,b,s=1,t=1):return tuple(s*x+t*y for x,y in zip(a,b))
def shift(G,e,r):
    i,j,k=e;a,b=(k+1)%3,(k+2)%3
    x,*U=G[i];y,*W=G[j];U[a]=V(U[a],W[a],x,r*y);W[b]=V(W[b],U[b],1,-r)
    out=list(G);out[i]=normalize(Q(1),map(lambda v:tuple(map(Q,v)),U))
    out[j]=normalize(y,map(lambda v:tuple(map(Q,v)),W))
    return tuple(out)
def kr(G,k):
    a,b=(k+1)%3,(k+2)%3
    return [tuple(x*y for x in t[a+1] for y in t[b+1]) for t in G]
def kernel(L):
    P={};R=[]
    for j,c in enumerate(L):
        v=list(map(Q,c));s=[Q(int(x==j)) for x in range(len(L))]
        for p,(i,w) in P.items():
            a=v[p]
            if a:
                v=[x-a*y for x,y in zip(v,i)];s=[x-a*y for x,y in zip(s,w)]
        if not any(v):R.append(tuple(s));continue
        p=next(i for i,v in enumerate(v) if v);a=v[p]
        P[p]=([x/a for x in v],[x/a for x in s])
    return list(P),R
def lifts(T,k,relation):
    out=[]
    for i,w in enumerate(relation):
        if not w:continue
        new=[];x,*F=T[i]
        for j,s in enumerate(relation):
            if i==j:continue
            y,*G=T[j]
            if s:G[k]=V(G[k],F[k],y,-s*x/w);y=Q(1)
            t=normalize(y,[list(map(Q,z)) for z in G])
            if t[0]:new.append(t)
        out.append((i,tuple(sorted(new))))
    return out
def actual(t):
    w,*F=t
    ff=[]
    for j,f in enumerate(F):
        v={}
        for q,H in zip(f,bases[j]):
            if q:
                for k,v0 in H:v[k]=v.get(k,0)+q*v0
        ff.append(sorted((i,x) for i,x in v.items() if x))
    g=[]
    for f in ff:
        s,a=primitive([Q(x) for i,x in f]);w*=s
        g.append([(i,z) for (i,_),z in zip(f,a) if z])
    return w,g
def score(T):
    u=[actual(t)[0] for t in T]
    good=all((w.denominator//3**max(0,-val3(w)))==1 for w in u)
    return [len(T),sum(val3(w)<0 for w in u),-sum(min(0,val3(w)) for w in u),good]
x=sp.Symbol('x')
def available(T):
    return [kernel(kr(T,k))[0] for k in range(3)]
def one(G,e,R):
    # Use unnormalized arrows: every column changes linearly, at most two,
    # so a full-rank minor determinant is degree at most two.
    i,j,k=e;a,b=(k+1)%3,(k+2)%3
    for ax,P in enumerate(R):
      if len(P)<len(G):continue
      a0,b0=(ax+1)%3,(ax+2)%3
      def cc(w):
        p,*U=G[i];q,*V0=G[j]
        U[a]=V(U[a],V0[a],p,w*q);V0[b]=V(V0[b],U[b],1,-w)
        L=kr(G,ax)
        L[i]=tuple(x*y for x in U[a0] for y in U[b0])
        L[j]=tuple(x*y for x in V0[a0] for y in V0[b0])
        return [[sp.Rational(v[z]) for z in P] for v in L]
      a0v=sp.Matrix(cc(0)).det();a1v=sp.Matrix(cc(1)).det();amv=sp.Matrix(cc(-1)).det()
      p=sp.Poly(a0v+(a1v-amv)/2*x+((a1v+amv)/2-a0v)*x*x,x)
      for s in sp.polys.polytools.ground_roots(p):
        if not s:continue
        t=shift(G,e,Q(int(s.p),int(s.q)))
        _,r=kernel(kr(t,ax))
        for J in r:
            for j,g in lifts(t,ax,J):
                yield (J,j,g,ax,str(s))
def go(depth=1):
    score_min=[8,8,8,True];wins=[];N=0;seen={C};rows=[(C,())];allrank7={}
    for d in range(depth):
        todo=[]
        for G,path in rows:
            R=available(G)
            for e in lines(G):
                for H,p,ts,ax,s in one(G,e,R):
                    N+=1; q=score(ts)
                    rec=(path,e,ax,s,p,tuple(map(str,H)),q)
                    if q[0]==7 and q[-1] and ts not in allrank7:allrank7[ts]=rec
                    if q[-1] and q<score_min:
                        score_min=q;wins=[rec];print('WIN',score_min,rec,flush=True)
                        f={'score':q,'source_sha':X.h,'local_packet':X.case,'terms':[dict(weight=str(w),vectors=F) for w,F in map(actual,ts)],
                            'steps':rec}
                        (D/'packet_8_exact_return_winner.json').write_text(json.dumps(f,indent=2)+'\n')
                    elif q==score_min:wins.append(rec)
                if d+1>=depth:continue
                for s in (-3,-2,-1,Q(-1,2),Q(1,2),1,2,3):
                    t=tuple(sorted(shift(G,e,s)))
                    if t not in seen:
                        seen.add(t);todo.append((t,(*path,(e,str(s)))))
        rows=todo
        print('depth',d+1,'next',len(rows),'checks with dependencies',N,'current',score_min,flush=True)
    (D/'packet_8_exact_return_result.json').write_text(json.dumps(dict(depth=depth,passed=N,minimum=score_min,seen=len(seen),wins=wins[:30]),indent=2)+'\n')
    if allrank7:
        soup=[dict(dx=q,terms=[dict(weight=str(w),vectors=F) for w,F in map(actual,t)]) for t,q in allrank7.items()]
        (D/'packet_8_exact_return_alternatives.json').write_text(json.dumps(soup,separators=(',',':'))+'\n')
        print('unique rank 7',len(soup),flush=True)
if __name__=='__main__':go(int(sys.argv[1]) if len(sys.argv)>1 else 1)
