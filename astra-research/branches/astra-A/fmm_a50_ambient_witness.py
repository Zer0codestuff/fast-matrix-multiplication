"""Lift the finite-quotient separating functional to a sparse ambient pair functional."""
from fmm_a45_saturated_fibers import *

def value(a,b,k):
   return 1 if a&k else (2 if b&k else 0)

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('audit',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
  sh,T=data(a.input);J=json.loads(a.audit.read_bytes());k=J['mode'];assert J['orthogonality_witness']
  _,_,coords,h,c=J['orthogonality_witness'];i,j=(k+1)%3,(k+2)%3
  D=[list(map(primitive,t)) for t in T];m,n=len(T[0][i]),len(T[0][j])
  X=[tensor(t[i][0],t[j][0]) for t in D];K=m*n;mask=(1<<K)-1
  S,E,O,_=saturation(X,K);B=[];W=[]
  V0=BitBasis(K)
  for t in X:
     if V0.insert(packd(t))[0]:B.append((t,0))
  for t in S:
     if V0.insert(packd(t))[0]:W.append(t)
  assert len(W)==len(h);B+=list(zip(W,h))
  Q=[]
  for t,w in B:
     u,v=packd(t)
     for b,x,y,z in Q:
        p0=value(u,v,b)
        if p0:
           u,v=tradd((u,v),(y,x) if p0==1 else (x,y),mask)
           w=(w-p0*z)%3
     b=(u|v)&-(u|v);assert b
     if v&b:u,v=v,u;w=-w%3
     Q.append((b,u,v,w))
  phi={}
  for b,u,v,w in reversed(Q):
      x=(w-sum(value(u,v,k0)*c0 for k0,c0 in phi.items()))%3
      if x:phi[b]=x
  sparse={i.bit_length()-1:t for i,t in phi.items()}
  def f(v):return sum(t*v.get(i,0) for i,t in sparse.items())%3
  assert all(f(t)==0 for t in X)
  assert [f(t) for t in W]==h
  x,y=J['orthogonality_witness'][:2];m0,n0,p0=sh[k:]+sh[:k]
  actual={(y*p0+t)*(p0*m0)+t*m0+x:1 for t in range(p0)}
  assert f(actual)==c!=0
  ans=dict(format=sh,mode=k,active_cuts=len(J['cuts']),rank_source=len(T),
        witness_tensor_slice=[x,y],pair_coordinate_value=[[u//n,u%n,y] for u,y in sorted(sparse.items())],
        value_on_slice_mod3=f(actual),values_on_quotient_generators=h)
  with a.out.open('x') as q:json.dump(ans,q,indent=2);q.write('\n')
  print(f'mode {k}, sparse witness with {len(sparse)} pair coefficients, slice value {f(actual)} mod 3',flush=True)
if __name__=='__main__':main()
