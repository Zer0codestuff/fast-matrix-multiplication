"""Bounded integer rank-preserving flips and exact projected-rank reductions on an entire principal atom."""
from fmm_a74_integral_pencil_pairs import *
from fmm_a73_slice_metric import rankp
from dataclasses import dataclass
import heapq

@dataclass(frozen=True,order=True)
class Tm:
    V:tuple
    s:int

def fact(v):
    g=gcd(*v)
    if not g:return (),0
    if next(x for x in v if x)<0:g=-g
    return tuple(x//g for x in v),g

def new(V,s=1,d=1):
    r=[]
    for v in V:
        z,g=fact(v)
        if not g:return None
        r.append(z);s*=g
    if s%d:return False
    return Tm(tuple(r),s//d)

def compact(T):
    R=defaultdict(int)
    for t in T:
        if t:R[t.V]+=t.s
    return tuple(Tm(u,v) for u,v in sorted(R.items()) if v)

def exact(T,shape):
    A={}
    for t in T:
        for i,j,k in product(*[[(q,z) for q,z in enumerate(v) if z] for v in t.V]):
             q=(i[0],j[0],k[0]);A[q]=A.get(q,0)+t.s*i[1]*j[1]*k[1]
    return [[[A.get((i,j,k),0) for k in range(shape[2])] for j in range(shape[1])] for i in range(shape[0])]

def groups(T):
    R=[defaultdict(list) for _ in range(3)]
    for i,t in enumerate(T):
       for k,x in enumerate(t.V):R[k][x].append(i)
    return R

def merge(T):
    T=compact(T)
    rew=True
    while rew:
        rew=False
        for k in range(3):
            i,j=(k+1)%3,(k+2)%3;G=defaultdict(list)
            for q,t in enumerate(T):G[t.V[i],t.V[j]].append(q)
            H=next((x for x in G.values() if len(x)>=2),None)
            if H is None:continue
            R=list(T[H[0]].V);R[k]=tuple(sum(T[h].s*z for h,z in zip(H,u)) for u in zip(*(T[h].V[k] for h in H)))
            T=compact([t for h,t in enumerate(T) if h not in H]+[new(R)])
            rew=True;break
    return T

def directions(x,y,Z):
    i=next((i for i,a in enumerate(x) if a),None)
    if i is None:return
    j=next((j for j in range(len(x)) if x[i]*y[j]-x[j]*y[i]),None)
    if j is None:return
    Q={(1,1),(-1,1),(2,1),(-2,1),(3,1),(-3,1),(1,2),(-1,2),(1,3),(-1,3)}
    for z in Z:
       a=z[i]*y[j]-z[j]*y[i];b=x[i]*z[j]-x[j]*z[i]
       if not a or not b:continue
       d=x[i]*y[j]-x[j]*y[i]
       if any(d*u-a*v-b*w for u,v,w in zip(z,x,y)):continue
       v=F(b,a);Q.add((v.numerator,v.denominator))
    return sorted(Q)

def moves(T):
    G=groups(T)
    for k,H in enumerate(G):
      i,j=(k+1)%3,(k+2)%3
      for W in H.values():
       for r0,r1 in combinations(W,2):
        for r,s in [(r0,r1),(r1,r0)]:
         x,y=T[r],T[s];xv,yv=x.V,y.V
         if xv[i]==yv[i] or xv[j]==yv[j]:continue
         L=set(directions(xv[i],yv[i],G[i]))
         for a,b in directions(tuple(y.s*z for z in yv[j]),tuple(-x.s*z for z in xv[j]),G[j]):
            L.add((a,b))
         for a,b in L:
            U=list(xv);W0=list(yv)
            U[i]=add(xv[i],yv[i],a=b,b=a)
            W0[j]=add(yv[j],xv[j],a=b*y.s,b=-a*x.s)
            p=new(U,x.s,b);q=new(W0,1,b)
            if p is False or q is False:continue
            if any(u and (abs(u.s)>400 or max(abs(z) for w in u.V for z in w)>24) for u in (p,q)):continue
            yield merge([t for z,t in enumerate(T) if z not in (r,s)]+[p,q])

def score(T):
    G=groups(T);h=0;z=0;b=0;mn=0
    for k,H in enumerate(G):
       i,j=(k+1)%3,(k+2)%3
       for W in H.values():
          if len(W)<2:continue
          h+=len(W)-1
          z+=(len(W)-1)*(len(W)-2)//2
          b+=int(len(W)==3)
    v=sum(abs(q) for t in T for z0 in t.V for q in z0)+sum(abs(t.s) for t in T)
    return (len(T),-min(h,20),-z,v,b)

def group_smith(T):
    for k,G in enumerate(groups(T)):
        i,j=(k+1)%3,(k+2)%3
        for w,J in G.items():
            z=len(J)
            if z<2:continue
            E=[[sum(T[t].s*T[t].V[i][a]*T[t].V[j][b] for t in J)
                for b in range(len(T[0].V[j]))] for a in range(len(T[0].V[i]))]
            if rankp(E,65521)>=z:continue
            S,B,C=smith(E)
            if len(S)>=z:continue
            R=[t for h,t in enumerate(T) if h not in J]
            for a,b,c in zip(S,B,C):
                q=[None]*3;q[k]=w;q[i]=b;q[j]=c
                R.append(new(q,a))
            return merge(R)
    return T

def pair_reduce(T):
    for k in range(3):
        i,j=(k+1)%3,(k+2)%3
        P=[tuple(a*b for a in x.V[i] for b in x.V[j]) for x in T]
        if rankp(P,65521)==len(P):continue
        L=model([tuple(map(F,v)) for v in P])
        for z in L:
          for a,c in enumerate(z):
            if not c:continue
            Y=[]
            for b,t in enumerate(T):
                if b==a:continue
                V=list(t.V)
                V[k]=add(V[k],T[a].V[k],a=t.s,b=-z[b]/c*T[a].s)
                p=primitive(V[k]);V[k]=p[0]
                if not any(V[k]):continue
                if p[1].denominator!=1:break
                Y.append(Tm(tuple(V),int(p[1])))
            else:return merge(Y)
    return T

def seeds(A,sh,charts):
    Q=[[tuple(map(int,v)) for v in eye(n)] for n in sh]
    R=[]
    for c in charts:
       for method in ('smith','pairs'):
          if method=='smith':W=reconstruct(A,c,'integer_basis',Q)
          else:W,_=solve(Q,A,c)
          Z=merge([new([tuple(int(x) for x in z) for z in u]) for u in W])
          assert exact(Z,sh)==A
          R.append(Z)
    return sorted(set(R),key=score)

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('scans',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--atom',type=int,default=11);p.add_argument('--seconds',type=int,default=100)
  p.add_argument('--width',type=int,default=22);p.add_argument('--depth',type=int,default=22)
  a=p.parse_args()
  sh,T=data(a.input);D=json.loads(a.scans.read_bytes());J=next(x for x in D['atoms'] if x['old_count']==a.atom)
  ids=J['ids'];Y,A=mk_compact(T,ids);ds=list(map(len,Y));Q=seeds(A,ds,J['results'])
  base=[len(W) for W in Q];seen=set(Q);start=time.monotonic();L=[];total=0
  winner=Q[0]
  for d in range(a.depth):
     if len(winner)<=a.atom or time.monotonic()-start>=a.seconds:break
     H=[];visited_before=len(seen)
     for U in Q:
        if time.monotonic()-start>=a.seconds:break
        for W in moves(U):
           if W in seen:continue
           seen.add(W)
           Z=group_smith(W);K=pair_reduce(Z)
           if K!=W:seen.add(K)
           if len(K)<len(winner):
               assert exact(K,ds)==A
               winner=K;print('better',d+1,len(K),len(seen),flush=True)
           if len(K)<=len(winner)+1:H.append(K)
     n=len(seen)-visited_before
     Q=heapq.nsmallest(a.width,set(H),key=score)
     L.append(dict(depth=d+1,considered=n,top=(score(Q[0]) if Q else None),queue=len(Q)))
     print(L[-1],flush=True)
     if not Q:break
  assert exact(winner,ds)==A
  V=[tuple(mix(Y[k],x) for k,x in enumerate(w.V)) for w in winner]
  V=[(sc(u,w.s),v,z) for (u,v,z),w in zip(V,winner)]
  local=a.output.with_name(a.output.stem+'-atom.json');render(sh,V,local)
  out=dict(format=sh,ids=ids,seed_ranks=base,computed=len(seen),best_integral_count=len(winner),
           exact_identity_in_saturated_coordinates=True,levels=L,
           scope='Bounded integer flip/Smith search; atomic count improvement is not an overall algorithm unless <= original count.')
  if len(winner)<=len(ids):
      name=a.output.with_name(a.output.stem+'-FULL-scheme.json');render(sh,[t for i,t in enumerate(T) if i not in ids]+V,name)
  with a.output.open('x') as q:json.dump(out,q,indent=2);q.write('\n')
if __name__=='__main__':main()
