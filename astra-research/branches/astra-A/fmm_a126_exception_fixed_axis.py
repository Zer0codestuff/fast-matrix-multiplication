"""Refine every two-exception candidate by its actual single retained factor axis."""
from fmm_a124_multi_axis_second_order import *
def solve_fixed(V,A,I,save=False):
    PP=[qproj(V,I[k],k) for k in range(3)]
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
  src,pr,in0,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());X=json.loads(in0.read_bytes());ids=X['ids']
  U,A=mk_compact(T,ids)
  V=[[coord(U[k],primitive(T[i][k])[0]) for k in range(3)] for i in ids]
  V=[[tuple(map(int,x)) for x in t] for t in V];A=np.asarray(A,dtype=np.int64)
  rows=[];wins=[]
  C=next(x for x in X['checks'] if x['radius']==2);assert C['complete']
  for i0,j0 in C['positive_slots']:
     i,j=ids.index(i0),ids.index(j0)
     for a,b in product(range(3),repeat=2):
        Q=[[] for _ in range(3)];Q[a].append(i);Q[b].append(j)
        ok,r,d,w=solve_fixed(V,A,Q,True)
        rows.append(dict(slots=[i0,j0],retained_axes=[a,b],rank=r,quotient_dims=d,dual=w,membership=ok))
        if ok:wins.append([i0,j0,a,b])
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,checks=rows,compatible=wins,
     scope='Two exceptional slots each retain an original mode line; allow arbitrary matrices in the other two modes.'),q,indent=2);q.write('\n')
  print(len(rows),len(wins),wins,flush=True)
if __name__=='__main__':main()
