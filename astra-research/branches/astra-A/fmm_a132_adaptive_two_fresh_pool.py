"""Exact lineage of both rank-one terms under added visible coordinates."""
from fmm_a129_two_fresh_rankone import *
def live(R,z):
    W=[];pairs=0;unordered=0
    for p,Q in R.items():
       r=Trit.add(z,p[::-1])
       if r not in R:continue
       W.extend(Q)
       if p<=r:
          pairs+=1
          unordered+=len(Q)*len(R[r]) if p!=r else len(Q)*(len(Q)+1)//2
    return W,pairs,unordered
def pursue(A,V,S,Q,k,i):
    F=[t[:] for t in S];F[k].append(i)
    E,t,L,d,S0=project(A,V,F);target=residual(E,t);assert any(target)
    mat=sorted(E.R.items());P={}
    def norm(w):
       x,y=w
       for j,(a,b) in mat:
          q=1<<j
          if x&q:x,y=E.add((x,y),(b,a))
          elif y&q:x,y=E.add((x,y),(a,b))
       return x,y
    for v,s in Q:
       z=list(v);z[k]=(*v[k],0)
       r=norm(enc(z,d))
       z[k]=tuple(0 for _ in v[k])+(1,)
       q=norm(enc(z,d))
       if s==2:r=r[::-1];q=q[::-1]
       for a,w in enumerate((r,E.add(r,q),E.add(r,q[::-1]))):
          if any(w):
             u=list(v);u[k]=(*v[k],a)
             P.setdefault(w,[]).append((tuple(u),s))
    out,x,y=live(P,target)
    return F,out,len(E.R),x,y
def main():
  import sys
  src,pr,in0,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());X=json.loads(in0.read_bytes());ids=X['ids']
  U,A=mk_compact(T,ids);V=[[coord(U[k],primitive(T[i][k])[0]) for k in range(3)] for i in ids]
  V=[[tuple(map(int,x)) for x in t] for t in V];A=np.asarray(A,dtype=np.int64)
  D=list(map(len,U));S=X['steps'][-1]['indices'];E,t,L,d,R=project(A,V,S)
  H=catalogue(E,d);target=residual(E,t);assert any(target) and target not in H
  Q,pairs,fac=live(H,target);del H
  print('initial live pool',len(Q),pairs,fac,flush=True)
  W=[dict(indices=S,factor_variants=len(Q),residue_pairs=pairs,factor_pairs=fac,quotient_rank=prod(d)-len(E.R))]
  start=time.monotonic();cap=65
  while len(Q) and not all(len(v)==s for v,s in zip(S,D)) and time.monotonic()-start<cap and len(Q)<420000:
      options=[(k,i) for i in range(max(D)) for k in range(3) if i<D[k] and i not in S[k]]
      best=None;step=[]
      for k,i in options:
          F,R,r,p,f=pursue(A,V,S,Q,k,i);x=len(R);step.append([k,i,x,p,f])
          if best is None or x<best[0]:best=(x,R,F,r,k,i,p,f)
          if x==0 or time.monotonic()-start>=cap:break
          # After actual candidates drop sharply, continue the adaptive search.
          if x*12<len(Q):break
      if best is None:break
      n,Q,S,r,k,i,p,f=best
      W.append(dict(indices=S,quotient_rank=prod(map(len,S))-r,factor_variants=n,residue_pairs=p,factor_pairs=f,changed=[k,i],options=step))
      print('step',k,i,list(map(len,S)),n,p,f,flush=True)
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,steps=W,excerpt=Q[:6],
      no_two_arbitrary_new_rankones=not bool(Q),elapsed=time.monotonic()-start,
      scope='Every full rank-one term in a two-term correction projects to a nonzero old rank-one term by A128. Exact complement hashing permits only factors in compatible pairs, and extends each normalized factor over all three digits.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
