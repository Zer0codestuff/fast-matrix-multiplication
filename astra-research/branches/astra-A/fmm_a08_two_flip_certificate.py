"""Global pair-dependency closure of all sequences of up to two rational elementary flips."""
from fmm_a06_quotient_flip import *
from dataclasses import dataclass

def tsub(z,y):
    out=dict(z)
    for i,x in y.items():
       w=out.get(i,0)-x
       if w:out[i]=w
       elif i in out:del out[i]
    return out

def moddict(z):return {i:z for i,x in z.items() if (z:=calc_mod(x))}

def col(T,k):
    i,j=(k+1)%3,(k+2)%3
    return [tensor(t[i],t[j]) for t in T]

def same(v,w):
    f=next(x for x in v if x);g=next(x for x in w if x)
    return sc(v,1/f)==sc(w,1/g)

def oris(D,k):
    R=[]
    for _,_,g,_ in D[k]:
       R.extend((u,v) for u in g for v in g if u!=v)
    return R

def cross(T,k,u,v):
    i,j=(k+1)%3,(k+2)%3
    return tensor(T[v][i],T[u][j])

def ratio(T,k,u,v):
    f=next(x for x in T[u][k] if x);g=next(x for x in T[v][k] if x)
    q=f/g
    assert T[u][k]==sc(T[v][k],q)
    return q

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  D=targets(T);orient=[oris(D,k) for k in range(3)]
  A=[tuple(tuple(map(calc_mod,v)) for v in t) for t in T]
  ES=[];B=[];exact=[None]*3;stats=Counter()
  for k in range(3):
     B.append(col(T,k))
     Km=Elim(col(A,k),P);ES.append(Km)
     Q=Elim(col(A,k)+[cross(A,k,u,v) for u,v in orient[k]],P)
     assert len(Q.hist)==len(T)+len(orient[k])
     stats[f'envelope_{k}']=len(Q.hist)
  def ex(k,z):
     if exact[k] is None:exact[k]=Elim(B[k])
     return exact[k].reduce(z)[0]
  def try_exact(K,U,ev,k,u,v,z):
     # First flip was along another mode, so projected span equals the
     # original span. Only generic membership candidates reach here.
     if ex(k,z):return False
     stats['exact_membership_candidates']+=1
     V=Elim(col(U,k));w,cs=V.reduce(z,trace=True);assert not w
     x={i:-v for i,v in cs.items()}
     r=ratio(U,k,u,v);pivot=x.get(u,0)-r*x.get(v,0)
     if not pivot:
       stats['zero_determinant_slope']+=1;return False
     lam=-1/pivot
     fraw(U,k,u,v,r,lam)
     p=next(iter(x));X=[]
     for j,t in enumerate(U):
       if j==p:continue
       y=list(t)
       if j in x:y[k]=add(t[k],U[p][k],b=-x[j]/x[p])
       if all(any(v) for v in y):X.append(tuple(y))
     save(shape,X,T,a.output,dict(first_flip=ev,second_flip=[k,u,v,str(lam)],relation={i:str(v) for i,v in x.items()}),dict(stats))
     return True
  # The first flip may create a new proportional direction only at these
  # finitely many exact rational parameters.
  S,_=inspect(T)
  for g,u,v,x in S:
    U=list(T);fraw(U,g,u,v,ratio(U,g,u,v),x)
    UG=targets(U)
    for k in range(3):
       if k==g:continue
       for p,q in oris(UG,k):
          z=cross(U,k,p,q);stats['special_second_queries']+=1
          try:w=ES[k].reduce(moddict(z))[0]
          except ValueError:w=None
          if w:continue
          if try_exact(K=None,U=list(U),ev=[g,u,v,str(x)],k=k,u=p,v=q,z=z):return
  # Otherwise the second flip uses an original pair. For disjoint pairs
  # its cross vector is constant and outside the original span. If there
  # is overlap its cross vector is affine in the first λ. The quotient
  # residual cannot vanish unless its two columns are dependent.
  for g in range(3):
    for u,v in orient[g]:
      U=list(T);rt=ratio(U,g,u,v);fraw(U,g,u,v,rt,F(1))
      for k in range(3):
        if k==g:continue
        bad_role_operand=u if k==(g+1)%3 else v
        for p,q in orient[k]:
           if bad_role_operand in (p,q):continue
           if not set((u,v))&set((p,q)):continue
           assert same(U[p][k],U[q][k])
           z=cross(T,k,p,q);w=tsub(cross(U,k,p,q),z)
           if not w:continue
           stats['generic_nonconstant_quotients']+=1
           zm=ES[k].reduce(moddict(z))[0];wm=ES[k].reduce(moddict(w))[0]
           assert zm
           if wm and canon_mod(zm)!=canon_mod(wm):continue
           ze,we=ex(k,z),ex(k,w)
           assert ze
           if not we or canon_F(ze)!=canon_F(we):continue
           h=min(ze);lam=-ze[h]/we[h]
           stats['generic_isolated_parameters']+=1
           zt=list(T);fraw(zt,g,u,v,rt,lam)
           if try_exact(K=None,U=zt,ev=[g,u,v,str(lam)],k=k,u=p,v=q,z=cross(zt,k,p,q)):return
      assert time.monotonic()-start<a.seconds
  report=dict(format=shape,old_rank=len(T),new_rank=None,stats=stats,special_first_flip_count=len(S),
     coverage='All up to two elementary rational flips then any pair-projection dependence elimination. Same-mode via full envelopes; changed modes via exact collision parameter list and affine quotient on surviving pairs.',
     input_sha256=hashlib.sha256(a.input.read_bytes()).hexdigest())
  with a.output.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(report)
if __name__=='__main__':main()
