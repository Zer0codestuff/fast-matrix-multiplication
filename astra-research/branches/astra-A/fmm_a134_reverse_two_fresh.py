"""Audit the A132 two-term exclusion in reversed coordinate order."""
from fmm_a132_adaptive_two_fresh_pool import *
def main():
  import sys
  src,pr,in0,audit,out=map(Path,sys.argv[1:]);sh,T=data(src);X=json.loads(in0.read_bytes());Y=json.loads(audit.read_bytes());ids=X['ids']
  U,A=mk_compact(T,ids);V=[[coord(U[k],primitive(T[i][k])[0]) for k in range(3)] for i in ids]
  V=[[tuple(map(int,x)) for x in t] for t in V];A=np.asarray(A,dtype=np.int64)
  S=X['steps'][-1]['indices'];E,t,L,d,R=project(A,V,S)
  H=catalogue(E,d);target=residual(E,t);assert any(target) and target not in H
  Q,pairs,fac=live(H,target);del H
  assert [len(Q),pairs,fac]==[Y['steps'][0]['factor_variants'],Y['steps'][0]['residue_pairs'],Y['steps'][0]['factor_pairs']]
  C=[dict(indices=S,factor_variants=len(Q),residue_pairs=pairs,factor_pairs=fac)]
  for k,i in reversed([w['changed'] for w in Y['steps'][1:]]):
     S,Q,r,p,f=pursue(A,V,S,Q,k,i)
     C.append(dict(indices=S,factor_variants=len(Q),residue_pairs=p,factor_pairs=f))
     print(k,i,len(Q),p,f,flush=True)
     if not Q:break
  assert not Q and Y['no_two_arbitrary_new_rankones']
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,steps=C,agrees=True),q,indent=2);q.write('\n')
if __name__=='__main__':main()
