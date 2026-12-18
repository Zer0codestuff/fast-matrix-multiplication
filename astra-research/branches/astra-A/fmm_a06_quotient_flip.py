"""One/two commuting rational flips via sparse relations in the two-factor quotient."""
from fmm_a03_targeted_flips import *
from dataclasses import dataclass

def sparse(v):
    return {i:x for i,x in enumerate(v) if x}

def tensor(x,y):
    n=len(y);x=sparse(x);y=sparse(y)
    return {i*n+j:u*v for i,u in x.items() for j,v in y.items()}

class Elim:
 def __init__(self,columns,prime=None):
   self.P=prime
   self.hist={}
   self.T=columns
   for j,x in enumerate(columns):
     v,cs=self.reduce(x,{j:1},trace=True)
     if not v:raise ValueError(('projection columns dependent',j,cs))
     i=min(v)
     f=pow(v[i],-1,prime) if prime else 1/v[i]
     if prime:
       self.hist[i]=({j:x*f%prime for j,x in v.items()},{j:x*f%prime for j,x in cs.items()})
     else:
       self.hist[i]=({j:x*f for j,x in v.items()},{j:x*f for j,x in cs.items()})
 def axpy(self,v,w,c):
   if self.P:
     for i,x in w.items():
       y=(v.get(i,0)-c*x)%self.P
       if y:v[i]=y
       elif i in v:del v[i]
   else:
     for i,x in w.items():
       y=v.get(i,0)-c*x
       if y:v[i]=y
       elif i in v:del v[i]
 def reduce(self,x,c=None,trace=False):
   if self.P:v={i:z for i,n in x.items() if (z:= int(n)%self.P)}
   else:v=dict(x)
   cs={} if c is None else dict(c)
   for i,(w,e) in self.hist.items():
     if i in v:
        g=v[i];self.axpy(v,w,g)
        if trace:self.axpy(cs,e,g)
   return v,cs

def canon_mod(x):
    h=min(x);u=pow(x[h],-1,P)
    return tuple(sorted((i,g*u%P) for i,g in x.items()))

def canon_F(x):
    h=min(x);u=1/x[h]
    return tuple(sorted((i,g*u) for i,g in x.items()))

def candidates(T,A,k,allow3=False):
    i,j=(k+1)%3,(k+2)%3
    F0=targets(T)[k]
    rows=[]
    for _,_,g,_ in F0:
      for p,q in combinations(g,2):
        for P0,Q0 in [(p,q),(q,p)]:
          pp,qq=next(v for v in T[P0][k] if v),next(v for v in T[Q0][k] if v)
          v=tensor(A[Q0][i],A[P0][j]); rows.append((P0,Q0,pp/qq,v))
    return rows

def fraw(T,k,p,q,ratio,lam):
    i,j=(k+1)%3,(k+2)%3
    a,b=list(T[p]),list(T[q])
    assert sc(b[k],ratio)==a[k]
    a[i]=add(a[i],b[i],b=lam)
    b[j]=add(b[j],a[j],b=-lam*ratio)
    T[p],T[q]=tuple(a),tuple(b)

def candidate_exact(T,k,indices,reduced,private):
    B=private['B'];vs=private['vs'];K=private['K'];zterms=[]
    if K is None:
       K=Elim(B)
       private['K']=K
    for J in indices:
       p,q,s,v=vs[J];e,cs=K.reduce(v,trace=True)
       zterms.append((p,q,s,v,e,cs))
    if len(indices)==1:
      if zterms[0][4]:return False,None
      alpha=[F(1)]
    else:
      x,y=(z[4] for z in zterms);assert len(indices)==2
      if not x or not y or canon_F(x)!=canon_F(y):return False,None
      j=min(x);alpha=[F(1),-x[j]/y[j]]
    cc={}
    for v,z in zip(alpha,zterms):
       K.axpy(cc,z[5],v)
    if not cc:return True,None
    W=list(T);targets=[]
    for v,z in zip(alpha,zterms):
       p,q,s,*_=z;u=cc.get(p,0)-s*cc.get(q,0)
       if not u:return True,None
       lam=-v/u
       fraw(W,k,p,q,s,lam)
       targets.append([p,q,str(s),str(lam)])
    piv=next(i for i,v in cc.items() if v);K0=cc[piv]
    Z=[]
    for i,w in enumerate(W):
       if i==piv:continue
       z=list(w)
       if i in cc:z[k]=add(w[k],W[piv][k],b=-cc[i]/K0)
       if all(any(v) for v in z):Z.append(tuple(z))
    return True,(Z,dict(mode=k,flips=targets,projected_relation=[(j,str(v)) for j,v in sorted(cc.items())]))

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  A=[tuple(tuple(map(calc_mod,v)) for v in row) for row in T];rep={}
  for k in range(3):
     i,j=(k+1)%3,(k+2)%3
     Bm=[tensor(t[i],t[j]) for t in A]
     Km=Elim(Bm,P)
     rows=candidates(T,A,k); q0=[];d=defaultdict(list)
     for n,(p,q,s,v) in enumerate(rows):
        v,_=Km.reduce(v)
        if not v:q0.append((n,))
        else:d[canon_mod(v)].append(n)
     q2=[]
     for group in d.values():
       for x,y in combinations(group,2):
          if not set(rows[x][:2])&set(rows[y][:2]):q2.append((x,y))
     stats=dict(mode=k,num_flips=len(rows),original_projected_rank=len(Bm),
                one_flip_modular_candidates=len(q0),two_flip_modular_disjoint_candidates=len(q2),exact_relations=0,exact_pivots=0)
     if q0 or q2:
       private=dict(B=[tensor(t[i],t[j]) for t in T],
          vs=[(p,q,s,tensor(T[q][i],T[p][j])) for p,q,s,_ in rows],K=None)
       for ids in q0+q2:
         assert time.monotonic()-start<a.seconds
         good,res=candidate_exact(T,k,ids,None,private)
         if good:stats['exact_relations']+=1
         if res:
           Z,cert=res;stats['exact_pivots']+=1;rep[str(k)]=stats
           return save(shape,Z,T,a.output,cert,rep)
     rep[str(k)]=stats;print(stats,flush=True)
     assert time.monotonic()-start<a.seconds
  report=dict(format=shape,old_rank=len(T),new_rank=None,stats=rep,
    coverage='All isolated single flips, and all disjoint pairs of flips in one fixed mode followed by dependence elimination in the two-factor projection. No plus or higher moves.',
    input_sha256=hashlib.sha256(a.input.read_bytes()).hexdigest())
  with a.output.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(report)
if __name__=='__main__':main()
