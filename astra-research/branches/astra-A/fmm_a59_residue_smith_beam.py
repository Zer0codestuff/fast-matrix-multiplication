"""Steer by missing residue directions and exact local Smith savings on newly touched groups."""
from fmm_a58_witness_guided_flips import *
from fmm_a32_force_rank2_contact import rank_parts
from fmm_a26_integral_smith_basis import apply
from fmm_a60_padic_pencils import candidates as adaptive_params

def prep_guide(W):
  S=[];C=[];mask=[]
  for row in W['results']:
     L=row['ambient_functionals']
     S.append([z['sparse_coefficients'] for z in L])
     C.append([pack(v) for v in zip(*(f['tensor_contraction'] for f in L))])
     mask.append((1<<len(L))-1)
  def pdata(t):
     P=[get(v) for v in t];q0=P[0][1]*P[1][1]*P[2][1];v=val(q0);J=[]
     for k in range(3):
       i,j=(k+1)%3,(k+2)%3;u,w=P[i][0],P[j][0]
       J.append(pack([sum(u[x]*w[y]*r for x,y,r in z)%3 for z in S[k]]))
     return (int(v<0),max(0,-v),J,max(abs(x) for v in t for x in v))
  def aggregate(P):
     B=[[z[2][k] for z in P if z[2][k][0] or z[2][k][1]] for k in range(3)]
     ds=[rank(B[k]+C[k],mask[k])-rank(B[k],mask[k]) for k in range(3)]
     return (sum(z[0] for z in P),sum(z[1] for z in P),sum(ds),max(z[-1] for z in P)),ds
  return pdata,aggregate

def local_saves(k,R,U):
    i,j=(k+1)%3,(k+2)%3
    # Integral products contribute zero to the principal parts. The exact
    # Smith transformation can be performed on the dirty subset alone.
    T=[]
    for r in R:
       w=[get(v) for v in U[r]];q=w[0][1]*w[1][1]*w[2][1]
       if val(q)<0:T.append((r,w[i][0],w[j][0],q))
    if len(T)<2:return
    e=max(-val(q) for _,_,_,q in T);den=3**e
    P0=sorted({x for _,b,c,q in T for x,z in enumerate(b) if z})
    P1=sorted({x for _,b,c,q in T for x,z in enumerate(c) if z})
    M=[[0]*len(P1) for _ in P0]
    for _,b,c,q in T:
       w=int(q*den)
       for uu,x in enumerate(P0):
          if b[x]:
             for vv,y in enumerate(P1):
                if c[y]:M[uu][vv]+=b[x]*c[y]*w
    opt=rank_parts(M,3,e)
    old=[sum(-val(q)>=e-v for _,_,_,q in T) for v in range(e)]
    if opt!=old:
       return (old[-1]-opt[-1],sum(old)-sum(opt),k,[r for r,_,_,_ in T])

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('witness',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);p.add_argument('--depth',type=int,default=3);p.add_argument('--padic',action='store_true');a=p.parse_args()
  start=time.monotonic();sh,T=data(a.input)
  pdata,aggregate=prep_guide(json.loads(a.witness.read_bytes()))
  Z=[pdata(t) for t in T];m,ds=aggregate(Z)
  best=(m,T,Z,[],ds);Q=[best];seen={key(T)};L=[]
  for d in range(a.depth):
    todo=[];cc=Counter()
    for s,U,P0,log,ds in Q:
      if time.monotonic()-start>a.seconds:break
      Ag=[defaultdict(list) for _ in range(3)]
      for i,t in enumerate(U):
         for k,v in enumerate(t):Ag[k][get(v)[0]].append(i)
      current=[]
      for k in range(3):
        for rr in Ag[k].values():
          for i,j in combinations(rr,2):
            for x,y in [(i,j),(j,i)]:

              ls=(F(1),F(-1),F(2),F(-2),F(3),F(-3),F(1,3),F(-1,3))
              if a.padic:
                 aa,left=adaptive_params(U,k,x,y)
                 cc['deep_pencils_left']+=len(left)
                 ls=tuple(sorted(set(ls)|set(aa)))
              for l in ls:
                X,Y=variants(U,k,x,y,l)
                if not all(any(z) for z in X+Y):continue
                dx,dy=pdata(X),pdata(Y); N=list(P0);N[x],N[y]=dx,dy
                sc0,info=aggregate(N);cc['tested']+=1
                if sc0[0]>37 or sc0[1]>48 or sc0[3]>200:continue
                W=list(U);W[x],W[y]=X,Y;J=log+[[k,x,y,str(l)]]
                gains=[]
                groups=set()
                for r in (x,y):
                   if not N[r][0]:continue
                   for k0 in range(3):
                      g=get(W[r][k0])[0]
                      rr0={u for u in Ag[k0].get(g,[]) if u not in (x,y) and N[u][0]}
                      rr0.update(u for u in (x,y) if N[u][0] and get(W[u][k0])[0]==g)
                      if len(rr0)>1:groups.add((k0,tuple(sorted(rr0))))
                for k0,rr0 in groups:
                   g=local_saves(k0,rr0,W)
                   if g:gains.append(g)
                if gains:
                   cc['smith_gains']+=1
                   _,_,k1,u=max(gains)
                   W,x0=apply(W,k1,u);N=[pdata(t) if i in u else w for i,(t,w) in enumerate(zip(W,N))]
                   sc0,info=aggregate(N);J=J+[dict(mode=k1,ids=u,smith=x0)]
                item=(sc0,W,N,J,info)
                if sc0<best[0]:best=item;print('better',sc0,info,J,flush=True)
                current.append(item)
      current.sort(key=lambda t:(t[0],t[4]))
      for item in current[:24]:
         h=key(item[1])
         if h not in seen:seen.add(h);todo.append(item)
    L.append(dict(cc));print(d+1,cc,'best',best[0],flush=True)
    if not todo:break
    Q=sorted(todo,key=lambda z:(z[0],z[4]))[:4]
  s,V,P,seq,ds=best
  f=a.out.with_name(a.out.stem+'-scheme.json');render(sh,V,f)
  rep=dict(format=sh,rank=len(T),score=[s[0],s[1],s[2],str(s[3])],missing_contraction_ranks=ds,sequence=seq,rounds=L,
      scope='Bounded rank-preserving search; no minimality claims.')
  with a.out.open('x') as q:json.dump(rep,q,indent=2);q.write('\n')
  print(rep)
if __name__=='__main__':main()
