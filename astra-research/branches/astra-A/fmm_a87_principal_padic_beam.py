"""Bounded Z[1/3] refactoring within each entire D13 principal atom."""
from fmm_a83_atom_integral_beam import *

def tnew(V,s=1,d=1):
    r=[]
    for v in V:
        z,g=fact(v)
        if not g:return None
        r.append(z);s*=g
    s=F(s)/d
    if s.denominator not in (1,3,9,27):return False
    return Tm(tuple(r),s)

def trim(T):
    T=compact(T);more=True
    while more:
        more=False
        for k in range(3):
            i,j=(k+1)%3,(k+2)%3;G=defaultdict(list)
            for q,t in enumerate(T):G[t.V[i],t.V[j]].append(q)
            H=next((x for x in G.values() if len(x)>=2),None)
            if H is None:continue
            R=list(T[H[0]].V)
            d=lcm(*(T[h].s.denominator for h in H))
            R[k]=tuple(sum(int(T[h].s*d)*z for h,z in zip(H,u)) for u in zip(*(T[h].V[k] for h in H)))
            x=tnew(R,1,d)
            assert x is not False
            T=compact([t for h,t in enumerate(T) if h not in H]+[x])
            more=True;break
    return T

def localkey(T):
    poles=tuple(v3(t.s.denominator) for t in T)
    h=sum(p>0 for p in poles)
    sh=score(T)
    return (len(T),h,sum(poles),sh[1],sh[2],sh[3],sh[4])

def neighbors(T):
    G=groups(T)
    for k,H in enumerate(G):
      i,j=(k+1)%3,(k+2)%3
      for W in H.values():
       for r0,r1 in combinations(W,2):
        for r,s in [(r0,r1),(r1,r0)]:
         x,y=T[r],T[s];xv,yv=x.V,y.V
         if xv[i]==yv[i] or xv[j]==yv[j]:continue
         L=set(directions(xv[i],yv[i],G[i]))
         d=lcm(x.s.denominator,y.s.denominator)
         x0,y0=int(x.s*d),int(y.s*d)
         for a,b in directions(tuple(y0*z for z in yv[j]),tuple(-x0*z for z in xv[j]),G[j]):L.add((a,b))
         for a,b in sorted(L):
            U=list(xv);W0=list(yv)
            U[i]=add(xv[i],yv[i],a=b,b=a)
            W0[j]=add(yv[j],xv[j],a=b*y0,b=-a*x0)
            p=tnew(U,x.s,b);q=tnew(W0,1,b*d)
            if p is False or q is False:continue
            if any(u and (abs(u.s)>300 or max(abs(z) for w in u.V for z in w)>24) for u in (p,q)):continue
            yield trim([t for z,t in enumerate(T) if z not in (r,s)]+[p,q])

def smith_neighbors(T):
    for k,G in enumerate(groups(T)):
        i,j=(k+1)%3,(k+2)%3
        for w,J in G.items():
            z=len(J)
            if z<2:continue
            d=lcm(*(T[t].s.denominator for t in J))
            E=[[sum(int(T[t].s*d)*T[t].V[i][a]*T[t].V[j][b] for t in J)
                for b in range(len(T[0].V[j]))] for a in range(len(T[0].V[i]))]
            S,B,C=smith(E)
            assert len(S)<=z
            R=[t for h,t in enumerate(T) if h not in J]
            for a,b,c in zip(S,B,C):
                q=[None]*3;q[k]=w;q[i]=b;q[j]=c
                R.append(tnew(q,a,d))
            if all(x is not False for x in R) and all(max(abs(y) for u in x.V for y in u)<=48 for x in R):
                yield trim(R)

def get_seed(T,Y,ids):
    R=[]
    for q in ids:
        vl=[primitive(z) for z in T[q]]
        v=[coord(Y[k],p[0]) for k,p in enumerate(vl)]
        assert all(all(x.denominator==1 for x in z) for z in v)
        v=[list(map(int,z)) for z in v]
        s=vl[0][1]*vl[1][1]*vl[2][1]
        R.append(tnew(v,s))
    return trim(R)

def plus(T):
    G=groups(T)
    for (r,x),(s,y) in product(enumerate(T),repeat=2):
      if r==s:continue
      for k in range(3):
        i,j=(k+1)%3,(k+2)%3
        X,Y,Z=x.V[k],x.V[i],x.V[j];U,V,W=y.V[k],y.V[i],y.V[j]
        if X==U or Y==V or Z==W:continue
        L={F(v) for v in (1,-1,3,-3)};M={F(v) for v in (1,-1,3,-3)}
        L|={-F(a,b) for a,b in directions(Z,W,G[j]) if F(a,b) not in (1,-1,2,-2,3,-3,F(1,2),F(-1,2),F(1,3),F(-1,3))}
        M|={F(a,b) for a,b in directions(U,X,G[k]) if F(a,b) not in (1,-1,2,-2,3,-3,F(1,2),F(-1,2),F(1,3),F(-1,3))}
        d=lcm(x.s.denominator,y.s.denominator)
        p0,p1=int(x.s*d),int(y.s*d)
        for l,m in product(sorted(L),sorted(M)):
           a0=tuple(t-l*u for t,u in zip(Z,W))
           a1=tuple(t+m*u for t,u in zip(U,X))
           a2=tuple(p0*l*t-p1*m*u for t,u in zip(Y,V))
           def V0(x0,x1,x2,s):
              r=[None]*3;r[k]=x0;r[i]=x1;r[j]=x2
              rr=[]
              for z in r:
                 d0=lcm(*(q.denominator for q in z));s/=d0
                 rr.append([int(q*d0) for q in z])
              return tnew(rr,s)
           if not any((primitive(g)[0] in G[e] for g,e in ((a0,j),(a1,k),(a2,i)) if any(g))):
              continue
           v0=V0(X,Y,a0,x.s);v1=V0(X,a2,W,F(1,d));v2=V0(a1,V,W,y.s)
           if any(v is False for v in (v0,v1,v2)):continue
           if any(v and max(abs(z) for w in v.V for z in w)>24 for v in (v0,v1,v2)):continue
           yield trim([v for h,v in enumerate(T) if h not in (r,s)]+[v0,v1,v2])
def qreduce(T):
    for k in range(3):
        i,j=(k+1)%3,(k+2)%3
        P=[tuple(a*b for a in x.V[i] for b in x.V[j]) for x in T]
        if rankp(P,65521)==len(P):continue
        for z in model([tuple(map(F,v)) for v in P]):
          for a,c in enumerate(z):
            if not c:continue
            R=[]
            for b,t in enumerate(T):
                if b==a:continue
                V=list(t.V)
                V[k]=add(V[k],T[a].V[k],a=t.s,b=-z[b]/c*T[a].s)
                if not any(V[k]):continue
                d=lcm(*(x.denominator for x in V[k]));V[k]=[int(x*d) for x in V[k]]
                u=tnew(V,1,d)
                if u is False:break
                R.append(u)
            else:yield trim(R)
def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('blocks',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--atoms',nargs='+',type=int,default=[11,10]);p.add_argument('--seconds',type=int,default=75)
  p.add_argument('--plus',action='store_true');p.add_argument('--width',type=int,default=25);p.add_argument('--depth',type=int,default=20)
  a=p.parse_args()
  sh,T=data(a.input);D=json.loads(a.blocks.read_bytes());rows=[]
  for at in a.atoms:
    ids=next(x for x in D['all_zero_sum_blocks'] if len(x)==at);Y,A=mk_compact(T,ids)
    ds=list(map(len,Y));seed=get_seed(T,Y,ids);assert exact(seed,ds)==A
    seen={seed};Q=[seed];start=time.monotonic();L=[]
    if a.plus:
        G=set(plus(seed));seen|=G
        Q=heapq.nsmallest(a.width*3,G,key=localkey)
        for g in Q:assert exact(g,ds)==A
        print('plus initial',at,len(G),flush=True)
    winner=seed;sk=localkey(seed)
    for d in range(a.depth):
       if time.monotonic()-start>=a.seconds:break
       H=[];visited_before=len(seen)
       for U in Q:
         if time.monotonic()-start>=a.seconds:break
         from itertools import chain
         for W in chain(neighbors(U),smith_neighbors(U),qreduce(U)):
            if W in seen:continue
            seen.add(W);w=localkey(W)
            if w<localkey(winner):
               assert exact(W,ds)==A
               winner=W
               print('better',at,d+1,w,len(seen),flush=True)
            if w[0]<=len(winner)+1:H.append((w,W))
       n=len(seen)-visited_before
       Q=[x[1] for x in heapq.nsmallest(a.width,H)]
       L.append(dict(depth=d+1,considered=n,top=(localkey(Q[0]) if Q else None),queue=len(Q)))
       if not Q:break
    assert exact(winner,ds)==A
    wk=localkey(winner);print('done',at,sk,wk,len(seen),flush=True)
    r=dict(atom=at,ids=ids,seed=sk,winner=wk,total=len(seen),ledger=L);rows.append(r)
    if wk[:3]<sk[:3]:
      V=[tuple(mix(Y[k],x) for k,x in enumerate(w.V)) for w in winner]
      V=[(sc(u,w.s),v,z) for (u,v,z),w in zip(V,winner)]
      name=a.output.with_name(a.output.stem+f'-{at}-FULL-scheme.json')
      render(sh,[t for i,t in enumerate(T) if i not in ids]+V,name)
      r['scheme']=str(name)
  with a.output.open('x') as q:json.dump(dict(format=sh,results=rows,scope='Bounded heuristic exact Z[1/3] beam on isolated atoms.'),q,indent=2,default=str);q.write('\n')
if __name__=='__main__':main()
