"""One arbitrary fresh term plus one slot retaining a single original factor: tiny quotient screen."""
from fmm_a128_adaptive_single_extra import *
def subproj(d,v):
    if not any(v):return np.eye(d,dtype=np.int64)
    p=next(i for i,x in enumerate(v) if x);si=pow(int(v[p]),-1,3)
    J=[i for i in range(d) if i!=p];X=np.eye(d,dtype=np.int64)[:,J]
    X[p,:]=[(-si*x)%3 for j,x in enumerate(v) if j!=p]
    assert not np.any(np.asarray(v)@X%3)
    return X
def solve_tiny(A,V,d,k,v):
    PP=[np.eye(n,dtype=np.int64) for n in d];PP[k]=subproj(d[k],v)
    B=[P.shape[1] for P in PP]
    W=[[((np.asarray(u[k],dtype=np.int64)@PP[k])%3).tolist() for k in range(3)] for u in V]
    Q=np.einsum('abc,ai,bj,ck->ijk',A,*PP,optimize=True)%3
    L=list(columns(B,W));E=Trit()
    for k,j in L:E.addbasis(j)
    t=Trit.enc((flat(index,B),int(Q[index])) for index in product(*map(range,B)))
    if not any(E.reduce(t)):return dict(relaxed_member=True,already_tangent=True,quotient_dims=B)
    a=min(range(3),key=lambda j:B[j]);C=linear_ext(E,t,B,a)
    if not C:return dict(relaxed_member=False,linear_axis=a,linear_candidates=0,quotient_dims=B)
    other=[j for j in range(3) if j!=a]
    for v in C:
       for u,w in product(*[list(projvec(B[j],3)) for j in other]):
          x=[None]*3;x[a]=v;x[other[0]]=u;x[other[1]]=w
          for s in (1,2):
             if test(E,t,B,x,s):return dict(relaxed_member=True,witness=x,scalar=s,
                            linear_axis=a,linear_candidates=len(C),quotient_dims=B)
    return dict(relaxed_member=False,linear_axis=a,linear_candidates=len(C),quotient_dims=B)
def main():
  import sys
  src,pr,in0,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());X=json.loads(in0.read_bytes());ids=X['ids']
  U,A=mk_compact(T,ids);V=[[coord(U[k],primitive(T[i][k])[0]) for k in range(3)] for i in ids]
  V=[[tuple(map(int,x)) for x in t] for t in V];A=np.asarray(A,dtype=np.int64)
  I=X['steps'][-1]['indices'];V=[[tuple(v[k][i] for i in I[k]) for k in range(3)] for v in V];A=A[np.ix_(*I)];d=list(map(len,I))
  R=[];H={};wins=[]
  for j,v in enumerate(V):
     for k in range(3):
         q=canon(v[k],3)
         if (k,q) not in H:H[k,q]=solve_tiny(A,V,d,k,q)
         res=H[k,q]
         R.append(dict(slot=ids[j],retained_mode=k,**res))
         if res['relaxed_member']:wins.append([ids[j],k])
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,section=I,cases=len(R),cached_tiny_models=len(H),
     remaining=wins,checks=R,scope='Necessary coordinate and retained-factor quotient, then exact rank-one membership.'),q,indent=2);q.write('\n')
  print(len(R),len(H),len(wins),wins,flush=True)
if __name__=='__main__':main()
