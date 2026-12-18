"""One/two exceptions allowed all two-factor variations; quotient out their factor lines."""
from fmm_a117_multi_axis_tangent_envelope import *
from math import prod

def qproj(V,I,k):
    n=len(V[0][k]);E=Span()
    for i in I:E.add(V[i][k])
    Q=np.asarray([E.rem([int(i==j) for i in range(n)]) for j in range(n)],dtype=np.int64)
    Q=Q[:,np.any(Q,axis=0)]
    assert Q.shape==(n,n-len(E.B))
    return Q

def solve(V,A,I,save=False):
    PP=[qproj(V,I,k) for k in range(3)]
    D=[P.shape[1] for P in PP]
    W=[[((np.asarray(v[k],dtype=np.int64)@PP[k])%3).tolist() for k in range(3)] for v in V]
    Q=np.einsum('abc,ai,bj,ck->ijk',A,*PP,optimize=True)%3
    L=list(columns(D,W));E=Trit()
    for k,j in L:E.addbasis(j)
    t=Trit.enc((flat(index,D),int(Q[index])) for index in product(*map(range,D)))
    u=E.reduce(t);W=None
    if any(u) and save:
       W=E.witness(t)
       assert all(E.dot(W,w)==0 for k,w in L)
       assert E.dot(W,t)!=0
       W=dict(coordinates=list(E.dec(*W)),pairing=E.dot(W,t))
    return not any(u),len(E.R),D,W

def main():
  import sys
  src,pr,out=map(Path,sys.argv[1:4]);n=int(sys.argv[4]) if len(sys.argv)>4 else 35
  sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(v for v in P['all_zero_sum_blocks'] if len(v)==n)
  U,A=mk_compact(T,ids)
  V=[[coord(U[k],primitive(T[i][k])[0]) for k in range(3)] for i in ids]
  V=[[tuple(map(int,x)) for x in t] for t in V];A=np.asarray(A,dtype=np.int64)
  rows=[];wins=[]
  start=time.monotonic()
  for i in range(len(V)):
      ok,r,d,w=solve(V,A,(i,),True)
      rows.append(dict(slot=ids[i],membership=ok,rank=r,quotient_dims=d,dual=w))
      if ok:wins.append(ids[i])
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,prototype='One slot may vary two factors on any of its axes; the others allow all tangent variations.',
      single_exceptions_compatible=wins,checks=rows,elapsed=time.monotonic()-start),q,indent=2);q.write('\n')
  print(n,'single exceptions compatible',wins,'time',time.monotonic()-start,flush=True)
if __name__=='__main__':main()
