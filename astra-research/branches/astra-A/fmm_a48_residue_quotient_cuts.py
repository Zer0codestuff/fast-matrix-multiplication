"""Global fixed-span residue obstruction via 2-row product quotient cuts and subspace branching."""
from fmm_a45_saturated_fibers import *
from random import Random

def linrows(K,q):
    # Canonical reduced row space over F3, for small coset dimension q.
    G={};M=(1<<q)-1
    for v in K:
       a,b=v
       for i,x in G.items():
          if a&i:a,b=tradd((a,b),neg(x),M)
          elif b&i:a,b=tradd((a,b),x,M)
       p=a|b
       if p:
          i=p&-p;x=norm((a,b))
          for h,z in list(G.items()):
             if z[0]&i:G[h]=tradd(z,neg(x),M)
             elif z[1]&i:G[h]=tradd(z,x,M)
          G[i]=x
    return tuple(v for i,v in sorted(G.items()))

def neg(x):return x[1],x[0]

def cokernel(rows,n):
    L=BitBasis(len(rows));K=[]
    for i in range(n):
       x=pack([r[i] for r in rows]);good,y=L.insert(x,{i:1})
       if not good:K.append(y)
    return K

def eliminate(cuts,q,cap):
  cuts.sort(key=lambda t:(sum(3**(q-len(x)) for x in t[0]),t[1]))
  V={()};stats=[]
  for A,key in cuts:
    W=set()
    for B in V:
      for C in A:
        X=linrows(B+C,q)
        if len(X)<q:W.add(X)
    if len(W)>cap:
      stats.append(dict(cut=key,state='cap',before=len(V),attempted=len(W)));continue
    V=W
    stats.append(dict(cut=key,branches=len(V),max_surviving_dim=max((q-len(x) for x in V),default=0)))
    if not V:break
  return V,stats

def construct(X,Y,SS,q,orient,more,deadline):
    m=len(X[0]);n=len(Y[0]);M=(1<<q)-1
    # Basis of the quotient slots, represented by matrix entries in the
    # old coordinate system. Rows are containers for images in the target.
    W=[]
    for a in range(m):
       W.append([[int(z.get(a*n+b,0)%3) for b in range(n)] for z in SS])
    points=[{a:x[a]%3 for a in range(m) if x[a]%3} for x in X]
    more0=[((i,1),) for i in range(m)]
    planes=list(combinations(more0,2))
    if more:
       R=Random(47122+orient)
       for z in range(more):
          a,b,c=R.sample(range(m),3)
          planes.append((((a,1),(b,R.randrange(1,3))),((c,1),)))
    cuts=[];mem={};seen=set();tested=0
    for a,b in planes:
      if time.monotonic()>deadline:break
      active=tuple(i for i,v in enumerate(points) if sum(v.get(j,0)*u for j,u in a)%3 or sum(v.get(j,0)*u for j,u in b)%3)
      if active not in mem:mem[active]=cokernel([Y[i] for i in active],n)
      O=mem[active];tested+=1
      if len(O)<2:continue
      wr=[];cr=[]
      for x in O:
        r=[sum(w*e*W[j][z][i] for j,e in a for i,w in x.items())%3 for z in range(q)]
        s=[sum(w*e*W[j][z][i] for j,e in b for i,w in x.items())%3 for z in range(q)]
        wr.append(pack(r));cr.append(pack(s))
      alt=[linrows(wr,q),linrows(cr,q),linrows([tradd(w,neg(c),M) for w,c in zip(wr,cr)],q),
           linrows([tradd(w,c,M) for w,c in zip(wr,cr)],q)]
      A=tuple(sorted(set(alt)))
      if () in A or A in seen:continue
      seen.add(A)
      cuts.append((A,(orient,list(a),list(b),len(O),len(active))))
    return cuts,tested,len(mem)

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--mode',type=int,default=0);p.add_argument('--seconds',type=int,default=80);p.add_argument('--more',type=int,default=0)
  a=p.parse_args();start=time.monotonic();sh,T=data(a.input);D=[list(map(primitive,t)) for t in T]
  V=[[x[k][0] for x in D] for k in range(3)];k=a.mode;i,j=(k+1)%3,(k+2)%3
  X,Y=V[i],V[j];m,n=len(X[0]),len(Y[0])
  old=[tensor(x,y) for x,y in zip(X,Y)]
  S,E,O,step=saturation(old,m*n)
  F=BitBasis(m*n)
  for v in old:F.insert(packd(v))
  SS=[]
  for z in S:
    if F.insert(packd(z))[0]:SS.append(z)
  q=len(SS);assert q==len(E.B)-len(O.B)
  W=[{(u%n)*m+u//n:w for u,w in z.items()} for z in SS]
  c1,t1,_=construct(X,Y,SS,q,i,a.more,start+0.52*a.seconds)
  print('primary cuts',t1,len(c1),q,flush=True)
  c2,t2,_=construct(Y,X,W,q,j,a.more,start+a.seconds)
  print('reverse cuts',t2,len(c2),q,flush=True)
  c=c1+c2
  K,records=eliminate(c,q,4096)
  report=dict(format=sh,rank=len(T),mode=k,coset_dimension=q,cuts_tested=[t1,t2],nonvacuous_cuts=[len(c1),len(c2)],
       remaining_linear_subspaces=len(K),remaining_dimensions=sorted(q-len(x) for x in K),
       remaining_rows=sorted(K),iterations=records,
       scope='Every rank-one residue projects to a 2-row rank-one matrix under each cut. Nonzero quotient classes surviving all cuts are only necessary candidates, not rank-one points.')
  with a.out.open('x') as q0:json.dump(report,q0,indent=2);q0.write('\n')
  print('coset rank-one necessary residue classes',len(K),report['remaining_dimensions'][:30],flush=True)
if __name__=='__main__':main()
