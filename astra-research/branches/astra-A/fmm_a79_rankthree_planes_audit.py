"""Audit the A77 quotient-plane certificate by direct rank-one triple sums."""
from fmm_a77_rankthree_planes import *
def triple():
    rr=[np.outer(x,y).reshape(-1)%3 for x,y in product(projvec(3,3),repeat=2)]
    vv=np.asarray(rr+[(2*x)%3 for x in rr],dtype=np.int64)
    assert len(vv)==338
    h=3**np.arange(9,dtype=np.int64)
    code=vv@h
    assert len(set(code))==len(vv)
    H={t:i for i,t in enumerate(code)}
    I=np.eye(3,dtype=np.int64).reshape(-1);out=[]
    for j,x in enumerate(vv):
        z=((I-x-vv)%3)@h
        for k in range(j+1,len(vv)):
            l=H.get(z[k],-1)
            if l>k:out.append((j,k,l))
    assert len(out)==234
    return vv.reshape(-1,3,3),np.asarray(out,dtype=np.int64)
def main():
  import sys
  inp=Path(sys.argv[1]);J=json.load(open(sys.argv[2]));old=json.load(open(sys.argv[3]));out=Path(sys.argv[4])
  sh,T=data(inp);ids=next(v['ids'] for v in J['optimal_relaxed_partition'] if v['dirty_size']==11)
  U,A=mk_compact(T,ids);E=chart(T,U,ids,0);base=Span(E)
  g1=[];g2=[];g3=[]
  for r,M in classify(E,(7,6),cap=3):
      [None,g1,g2,g3][r].append(sum(M,[]))
  assert len(g1)==20 and len(g2)==336 and len(g3)==3651
  c=Span(g1+g2);assert len(c.B)==9
  P=Span(c.rem(sum(M,[])) for M in A);assert len(P.B)==2
  I,J=P.B.keys()
  remain=np.asarray([base.rem([int(i==j) for i in range(42)]) for j in range(42)],dtype=np.int64)
  remain=remain[:,np.any(remain,axis=0)];assert remain.shape==(42,31)
  hs=3**np.arange(31,dtype=np.int64)
  VV,S=triple();quots={};P=Counter();N=0;bad=0;np00=0
  for e in g3:
      w=canon(c.rem(e),3)
      if not any(w):continue
      N+=1;h=(w[I],w[J]);assert any(h)
      X,Y=fact3(matrix(e,7,6));R=(X@VV@Y).reshape(-1,42)@remain%3
      R0=R[S]
      assert np.all(R0.sum(axis=1)%3==0)
      A0=np.concatenate([R0,(R0[:,0]-R0[:,1])[:,None,:]%3],axis=1)
      z=np.argmax(A0!=0,axis=2)
      v=np.take_along_axis(A0,z[:,:,None],axis=2)
      Q=np.sort((A0*v%3)@hs,axis=1)
      K={tuple(int(x) for x in t) for t in Q if t[0]>0}
      P[h]+=len(K)
      for q in K:
         if q not in quots:quots[q]=h
         elif quots[q]!=h:bad+=1
  assert [N,len(quots),bad]==[old['rank3_outside_lowrank_span'],old['quotient_planes'],old['cross_events']]
  assert sorted([[list(k),v] for k,v in P.items()])==old['class_hits']
  result=dict(atom=11,mode=0,raw_rank_counts=[len(g1),len(g2),len(g3)],rank3_outside_lowrank_span=N,
      quotient_planes=len(quots),class_hits=sorted([[list(k),v] for k,v in P.items()]),
      cross_events=bad,agrees=True,method='Enumerate rank-one triples summing to I in 3x3 with a direct coefficient hash, then lift them and use all four quotient lines.')
  with out.open('x') as q:json.dump(result,q,indent=2);q.write('\n')
  print(result)
if __name__=='__main__':main()
