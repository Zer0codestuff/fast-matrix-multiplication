"""Enumerate the exact mod-27 lift fiber by conditioning and eliminating all pure-quadratic terms."""
from fmm_a99_hensel_quadratic import *

def solve(M):
    A=M.copy()%3;n,p=A.shape;w=0;I=[]
    for j in range(p-1):
       z=np.flatnonzero(A[w:,j])
       if not len(z):continue
       k=w+z[0];A[[w,k]]=A[[k,w]]
       if A[w,j]==2:A[w,j:]=2*A[w,j:]%3
       v=A[:,j:j+1].copy();v[w]=0
       A[:,j:]=(A[:,j:]-v*A[w:w+1,j:])%3
       w+=1;I.append(j)
       if w==n:break
    if np.any(A[w:,-1]):return None
    F=sorted(set(range(p-1))-set(I))
    z=np.zeros(p-1,dtype=np.int64);z[I]=A[:w,-1]
    Q=np.eye(p-1,dtype=np.int64)[F]
    Q[:,I]=-A[:w,F].T%3
    return z,Q.T

def conditioned(G,X,known):
    a,B,C=G;h=B.shape[1];q=len(a);m=len(X);Y=sorted(set(range(h))-set(X));n=len(Y)
    assert h==m+n
    M=C[:,Y,:][:,:,Y];u,v=np.triu_indices(n)
    _,P,I,_=echelon(M[:,u,v]);U=P[len(I):]
    assert len(U) and not np.any((U@M[:,u,v])%3)
    ax=a;Bx=B[:,X];By=B[:,Y]
    Cx=C[:,X,:][:,:,X]
    Cy=B[:,Y];My=M
    Z=C[:,X,:][:,:,Y]+C[:,Y,:][:,:,X].swapaxes(1,2)
    a0=U@ax%3;X0=U@Bx%3;Y0=U@By%3
    CX=(U@Cx.reshape(q,-1)).reshape(-1,m,m)%3
    Z0=(U@Z.reshape(q,-1)).reshape(-1,m,n)%3
    hist=Counter();candidates=[];tested=0
    for tup in product(range(3),repeat=m):
       x=np.asarray(tup,dtype=np.int64)
       a1=(a0+X0@x+np.einsum('ijk,j,k->i',CX,x,x))%3
       B1=(Y0+np.einsum('ijk,j->ik',Z0,x))%3
       ans=solve(np.column_stack([B1,-a1]))
       if ans is None:
           hist[-1]+=1;continue
       t,A=ans;k=A.shape[1];hist[k]+=1
       ac=(ax+Bx@x+np.einsum('ijk,j,k->i',Cx,x,x))%3
       bc=(Cy+np.einsum('ijk,j->ik',Z,x))%3
       for h0 in product(range(3),repeat=k):
          y=(t+A@np.asarray(h0,dtype=np.int64))%3;tested+=1
          if np.any((ac+bc@y+np.einsum('ijk,j,k->i',My,y,y))%3):continue
          z=np.zeros(h,dtype=np.int64);z[X]=x;z[Y]=y
          assert not np.any((a+B@z+np.einsum('ijk,j,k->i',C,z,z))%3)
          candidates.append(known(z))
    return dict(fixed_indices=list(X),variable_indices=Y,quadratic_combinations_eliminated=len(U),
        free_histogram={str(k):v for k,v in sorted(hist.items())},fixed_cases=sum(hist.values()),
        remaining_full_candidates_tested=tested,total_solutions=len(candidates),
        solutions=sorted(candidates))

def main():
  import sys
  src,pr,wit,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(y['ids'] for y in P['atoms'] if y['old_count']==11)
  U,A=mk_compact(T,ids);ds=list(map(len,U));R,d=source(wit);assert d==ds
  A=np.asarray(A,dtype=np.int64)
  F,info=equations(R,A);info['terms']=len(R)
  assert F is not None
  f=info.pop('f');info.pop('solution_for')
  G,z,E,L=reduce_linear(F);assert G is not None and G[1].shape[1]==16
  info['linear_elimination']=L
  def confirm(x):
     w=(z+E@x)%3;assert not np.any(f(w));return w.tolist()
  A0=conditioned(G,list(range(8)),confirm)
  B0=conditioned(G,list(range(1,16,2)),confirm)
  assert A0['solutions']==B0['solutions']
  info['independent_splits']=[A0,B0]
  info['all_mod9_lifts_fail_mod27']=not A0['solutions']
  with out.open('x') as q:json.dump(info,q,indent=2);q.write('\n')
  print(info,flush=True)
if __name__=='__main__':main()
