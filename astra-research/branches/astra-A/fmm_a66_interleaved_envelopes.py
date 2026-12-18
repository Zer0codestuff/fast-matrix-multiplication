"""One interleaved B/C flip followed by arbitrary A-group rebasing: whole parameter spans."""
from fmm_a64_full_same_mode_envelope import *
from fmm_a03_targeted_flips import inspect,flipped

def prep(F):
   P0=[];dirs={}
   for t,p,q in F:
      x,y=primitive(t[p])[0],primitive(t[q])[0]
      dirs.setdefault((x,y),tensor(x,y))
   return dirs

def gram(K,vals):
   span=[]
   for z in vals:
      v=K.reduce(moddict(z))[0]
      for i,w in span:
         if i in v:K.axpy(v,w,v[i])
      if not v:return False
      i=min(v);f=pow(v[i],-1,P);span.append((i,{u:t*f%P for u,t in v.items()}))
   return True

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('cuts',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();sh,T=data(a.input);D=[list(map(primitive,t)) for t in T]
  V=[[x[k][0] for x in D] for k in range(3)]
  J=json.loads(a.cuts.read_bytes());k=J['mode'];i,j=(k+1)%3,(k+2)%3
  X,Y=V[i],V[j];m,n=len(X[0]),len(Y[0])
  P0=[tensor(x,y) for x,y in zip(X,Y)]
  E0=targets(T)
  Kpairs=[(r,r) for r in range(len(T))]+[(v,u) for u,v in oris(E0,k)]
  G=[tensor(X[u],Y[v]) for u,v in Kpairs]
  basic={(X[u],Y[v]) for u,v in Kpairs}
  large=Elim([moddict(x) for x in G],P);assert len(large.hist)==len(G)
  S,E,_old,_=saturation(G,m*n)
  O=BitBasis(m*n)
  for z in P0:O.insert(packd(z))
  O0=BitBasis(m*n)
  for z in P0:O0.insert(packd(z))
  W=[z for z in S if O.insert(packd(z))[0]]
  q=len(W)
  B=BitBasis(m*n)
  for h,z in enumerate(W):assert B.insert(O0.reduce(packd(z))[0],{h:1})[0]
  aa,bb,cc=sh[k:]+sh[:k];Ct=[]
  for u in range(aa):
     for v in range(bb):
        z=packd({(v*cc+t)*(cc*aa)+t*aa+u:1 for t in range(cc)})
        Ct.append(pack(coeffs(B,O0.reduce(z)[0],q)))
  Q=[(quotient_witness(W,X,Y,k,i,j,m,n,a0['cut']),a0['cut']) for a0 in J['iterations']]
  N,_=inspect(T); events=defaultdict(list)
  for h,u,v,l in N:events[h,u,v].append(l)
  rows=[];stats=Counter();complete=True
  for h in (i,j):
    for u,v in oris(E0,h):
      if time.monotonic()-start>a.seconds:complete=False;break
      f1,f2=(h+1)%3,(h+2)%3
      bad=u if f1==k else v
      good=v if bad==u else u
      group_bad=[list(rr) for _,_,rr,_ in E0[k] if bad in rr][0]
      group_good=[list(rr) for _,_,rr,_ in E0[k] if good in rr][0]
      W0=[r for r in group_good if r!=bad]
      def expand(r,s):
         if r==u and s==f1:return [u,v]
         if r==v and s==f2:return [u,v]
         return [r]
      addpairs=set()
      def enter(r,s):
        for u0,v0 in product(expand(r,i),expand(s,j)):
           uv=(X[u0],Y[v0])
           if uv not in basic:addpairs.add(uv)
      # Only the retained-A partner changes one of the visible factors
      # inside a surviving generic group. All other derivative crosses are old.
      for r in W0:
         enter(good,r);enter(r,good)
      for l in events[h,u,v]:
         U=flipped(T,h,u,v,l)
         target={z for z in range(len(T)) if primitive(U[bad][k])[0]==primitive(U[z][k])[0]}
         for t in target:
            enter(bad,t);enter(t,bad)
         if good in target:
           for t in target:enter(good,t);enter(t,good)
      extra=[tensor(x,y) for x,y in sorted(addpairs)]
      stats['rational_interleaving_pencils']+=1
      if not gram(large,extra):
         stats['unresolved_modular_span_dependence']+=1
         rows.append(dict(mode=h,terms=[u,v],extra_count=len(extra),excluded=None));continue
      E1=BitBasis(m*n);E1.B=list(E.B);S1=list(S); Z=[];depth=[]
      for z in extra:
         y,d=adjoin(z,S1,E1)
         assert E1.insert(packd(y),{len(S1):1})[0]
         S1.append(y);Z.append(y);depth.append(d)
      q1=q+len(Z);cou=[];M=(1<<q1)-1
      for (F,f),tag in Q:
         R0,R1=[],[];R=F+[f(z) for z in Z]
         for r in zip(*R):
            R0.append(pack([x for x,y in r]));R1.append(pack([y for x,y in r]))
         L=[linrows(R0,q1),linrows(R1,q1),linrows([tradd(x,neg(y),M) for x,y in zip(R0,R1)],q1),linrows([tradd(x,y,M) for x,y in zip(R0,R1)],q1)]
         A=tuple(sorted(set(L)))
         if () not in A:cou.append((A,tag))
      K,rr=eliminate(cou,q1,4096); span=[]
      for r in K:
         F0=cokernel([vector(x,q1) for x in r],q1)
         span.extend(pack([w.get(z,0) for z in range(q1)]) for w in F0)
      r=len(linrows(span,q1));t=len(linrows(span+Ct,q1))
      stats['whole_interleaving_envelope_excluded' if t>r else 'possible_interleaving_escape']+=1
      rows.append(dict(mode=h,terms=[u,v],extra_count=len(extra),extra_3adic_depth=depth,
                       survivor_span=r,span_plus_contraction=t,excluded=t>r))
    if not complete:break
  report=dict(format=sh,intended_rebase_mode=k,rank_source=len(T),complete=complete,stats=stats,cases=rows,
    scope='One elementary flip in either other mode (any λ) followed by any number of omitted-mode group flips. No preceding flips are included. Whole span envelopes overcount, so exclusion is rigorous.')
  with a.out.open('x') as q0:json.dump(report,q0,indent=2);q0.write('\n')
  print(stats,complete,flush=True)
if __name__=='__main__':main()
