"""One tensor-index deletion with exact weighted free-row annihilation."""
from fmm_a01_extract import *
from fmm_a03_targeted_flips import render
import numpy as np
from itertools import product

def trans(v,a,b):return tuple(v[i*b+j] for j in range(b) for i in range(a))
def rotate(shape,T,k,flip):
    d=shape[k:]+shape[:k];M=[t[k:]+t[:k] for t in T]
    if not flip:return d,M
    m,n,p=d
    return (m,p,n),[(trans(w,p,m),trans(v,n,p),trans(u,m,n)) for u,v,w in M]

def betas(T,m,p):
    J=Counter()
    for b in range(m):J[tuple(F(i==b) for i in range(m))]+=0
    for _,_,W in T:
       w=[W[j*m:(j+1)*m] for j in range(p)]
       r=next(z for z in w if any(z))
       i=next(i for i,x in enumerate(r) if x)
       z=sc(r,1/r[i])
       if all(x==sc(z,x[i]) for x in w):J[z]+=1
    return J

def matinv(A):
    if not A:return []
    n=len(A)
    m=[list(x)+[F(int(i==j)) for j in range(n)] for i,x in enumerate(A)]
    for i in range(n):
       j=next(j for j in range(i,n) if m[j][i])
       m[i],m[j]=m[j],m[i]
       m[i]=list(sc(m[i],1/m[i][i]))
       for j in range(n):
           if j!=i and m[j][i]:m[j]=list(add(m[j],m[i],b=-m[j][i]))
    return [r[n:] for r in m]

def choose(U,W,labels,m,n,p,beta,search):
    b=np.asarray([calc_mod(x) for x in beta],dtype=np.int64)
    r=next(i for i,z in enumerate(b) if z)
    free=np.flatnonzero(np.arange(m)!=r)
    H=np.einsum('trc,r->tc',U,b)%P
    b=(b*pow(int(b[r]),-1,P))%P
    WW=(W[:,:,free]-W[:,:,r,None]*b[free])%P
    gone=~np.any(WW,axis=(1,2))
    basis={}; idx=[];active=Counter(v for v,f in zip(labels,gone) if not f)
    order=sorted(range(len(U)),key=lambda i:(-active[labels[i]],i))
    if search:
       # Secondary objectives among ties keep the greedy optimum for group
       # multiplicities, while probing additional nonparallel dependencies.
       rng=np.random.default_rng(search); rr=rng.random(len(U))
       order=sorted(range(len(U)),key=lambda i:(-active[labels[i]],float(rr[i])))
    for i in order:
       if gone[i]:continue
       v=H[i,:].copy()
       for j,w in basis.items():
          if v[j]:v=(v-v[j]*w)%P
       pp=np.flatnonzero(v)
       if len(pp):
          j=int(pp[0]);basis[j]=(v*pow(int(v[j]),-1,P))%P;idx.append(i)
          if len(idx)==n:break
    J=list(basis)
    V=U[:,free,:].reshape(len(U),(m-1)*n).copy()
    if J:
       A=H[np.ix_(idx,J)].copy();B=V[idx,:].copy()
       for i in range(len(idx)):
          j=next(j for j in range(i,len(idx)) if A[j,i])
          A[[i,j]]=A[[j,i]];B[[i,j]]=B[[j,i]]
          v=pow(int(A[i,i]),-1,P);A[i]=(A[i]*v)%P;B[i]=(B[i]*v)%P
          x=A[:,i].copy();x[i]=0;A=(A-x[:,None]*A[i])%P;B=(B-x[:,None]*B[i])%P
       V=(V-(H[:,J]@B))%P
    gone|=~np.any(V,axis=1)
    return int(np.count_nonzero(gone)),idx,J

def reconstruct(T,shape,b,ids,J):
    m,n,p=shape
    r=next(j for j,z in enumerate(b) if z)
    free=[j for j in range(m) if j!=r]
    H=[tuple(sum(U[q*n+j]*v for q,v in enumerate(b)) for j in J) for U,_,_ in T]
    U0=[tuple(U[h*n+j] for h in free for j in range(n)) for U,_,_ in T]
    Hi=matinv([H[j] for j in ids])
    M=[mix([U0[j] for j in ids],v) for v in Hi]
    Z=[]
    for i,(U,V,W) in enumerate(T):
      W0=tuple(W[j*m+t]-W[j*m+r]*b[t]/b[r] for j in range(p) for t in free)
      U1=add(U0[i],mix(M,H[i]),b=-1) if M else U0[i]
      if any(W0) and any(U1):Z.append((U1,V,W0))
    return Z

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--variants',type=int,default=3);p.add_argument('--seconds',type=int,default=90)
  a=p.parse_args(); assert 1<=a.variants<=12
  start=time.monotonic();shape,T=data(a.input)
  allstats=[];rounds=[]
  for k,flip in product(range(3),(False,True)):
    d,Y=rotate(shape,T,k,flip);m,n,p=d
    if m<2:continue
    U=np.asarray([[calc_mod(z) for z in t[0]] for t in Y],dtype=np.int64).reshape(-1,m,n)
    W=np.asarray([[calc_mod(z) for z in t[2]] for t in Y],dtype=np.int64).reshape(-1,p,m)
    group=defaultdict(list)
    for i,t in enumerate(Y):
      f=next(v for v in t[0] if v);group[sc(t[0],1/f)].append(i)
    labels=[None]*len(Y)
    for j,g in enumerate(group.values()):
      for t in g:labels[t]=j
    B=betas(Y,m,p)
    rows=[]
    for b,direct in B.items():
      if not any(calc_mod(x) for x in b):continue
      # reconstruct assumes the same pivot coordinate as modulo p.
      if not calc_mod(next(x for x in b if x)):continue
      for z in range(a.variants):
        w,ids,J=choose(U,W,labels,m,n,p,b,z)
        rows.append((w,ids,J,b,direct,z))
        assert time.monotonic()-start<a.seconds
    h=[]
    for w,ids,J,b,direct,z in sorted(rows,key=lambda t:(-t[0],t[4],t[5]))[:3]:
      Z=reconstruct(Y,d,b,ids,J);s=(m-1,n,p)
      assert len(Z)>=len(T)-w
      label=dict(format=s,rank=len(Z),rotation=k,transpose=flip,mod_rank=len(T)-w,
          pivot_indices=ids,pivot_columns=J,annihilator=list(map(str,b)),variants=z,direct_losses=direct)
      h.append(label);rounds.append((label,s,Z))
    allstats.append(dict(rotation=k,transpose=flip,directions=len(B),variants=a.variants,best=h))
    print(allstats[-1]['best'][0],flush=True)
  out=dict(source_format=shape,source_rank=len(T),results=allstats)
  with a.output.open('x') as q:json.dump(out,q,indent=2);q.write('\n')
  D={}
  for tag,s,Z in rounds:
    g=tuple(sorted(s))
    if g not in D or len(Z)<len(D[g][2]):D[g]=(tag,s,Z)
  for g,(tag,s,Z) in D.items():
    fn=a.output.with_name(a.output.stem+'-'+'x'.join(map(str,g))+'-scheme.json')
    render(s,Z,fn)
if __name__=='__main__':main()
