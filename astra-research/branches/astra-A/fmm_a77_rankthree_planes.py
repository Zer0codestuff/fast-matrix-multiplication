"""Enumerate all dimension-two residue extensions for A71 atom11 mode0."""
from fmm_a76_quotient_rank_metric import *
from itertools import combinations

def fact3(M):
    E=Span();J=[]
    for i,c in enumerate(zip(*M)):
        if E.add(c):J.append(i)
    assert len(J)==3
    P=[[row[j] for j in J] for row in M]
    F0=Span();I=[]
    for j,u in enumerate(P):
        if F0.add(u):I.append(j)
    C=[P[i] for i in I];Ci=np.asarray(matinv([list(map(F,r)) for r in C]),dtype=object)
    Ci=np.asarray([[a.numerator*pow(a.denominator,-1,3)%3 for a in b] for b in Ci],dtype=np.int64)
    Q=Ci@np.asarray([M[i] for i in I],dtype=np.int64)%3
    P=np.asarray(P,dtype=np.int64)
    assert np.array_equal(P@Q%3,M)
    return P,Q

def chairs():
    L=[];R=[]
    for cols in combinations(projvec(3,3),3):
       if rankp(cols,3)<3:continue
       C=[list(r) for r in zip(*cols)]
       Ci=matinv([list(map(F,r)) for r in C])
       L.append(C);R.append([[a.numerator*pow(a.denominator,-1,3)%3 for a in b] for b in Ci])
    assert len(L)==234
    return np.asarray(L,dtype=np.int64),np.asarray(R,dtype=np.int64)

def keys(M,LC,RC,RT,pp):
    P,Q=fact3(M)
    X=P@LC%3;Y=RC@Q%3
    Z=np.swapaxes(X,1,2)[:,:2,:,None]*Y[:,:2,None,:]%3
    Z=Z.reshape(len(LC),2,-1)@RT%3
    K=np.stack([Z[:,0],Z[:,1],(Z[:,0]+Z[:,1])%3,(Z[:,0]-Z[:,1])%3],axis=1)
    h=np.argmax(K!=0,axis=2)
    a=np.take_along_axis(K,h[:,:,None],axis=2)
    # Canonical F3 coordinates with first nonzero 1.
    z=np.sort((a*K%3)@pp,axis=1)
    assert np.array_equal(np.sum(Z,axis=1)%3,(-((X[:,:,2,None]*Y[:,2,None,:]).reshape(len(LC),-1)@RT))%3)
    return {(int(row[0]),int(row[1])):i for i,row in enumerate(z) if row[0]>0}

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('blocks',type=Path);p.add_argument('output',type=Path);a=p.parse_args()
  sh,T=data(a.input);D=json.loads(a.blocks.read_bytes());B=next(x for x in D['optimal_relaxed_partition'] if x['dirty_size']==11)
  ids=B['ids'];Y,A=mk_compact(T,ids);k=0
  E=chart(T,Y,ids,k);S=rot(A,k);P=Span(E)
  d,n=len(S[0]),len(S[0][0]);V=np.asarray(E,dtype=np.int64)%3
  # The independent rank-two-secant census certifies no outside rank-one
  # line adds a nonold direction. We recheck S_2=S_1 here independently.
  G=[Span() for _ in range(3)];F3=[];H=Counter();g=projvec(len(E),3)
  while L:=list(islice(g,2048)):
     X=(np.asarray(L,dtype=np.int64)@V)%3;Q=batch_rank(X.reshape(-1,d,n),3)
     for r in (1,2,3):
       J=np.flatnonzero(Q==r);H[r]+=len(J)
       for j in J:
          u=X[j].tolist()
          if r<3:G[r].add(u)
          else:F3.append(u)
  C=Span([*G[1].B.values(),*G[2].B.values()])
  assert len(C.B)==len(G[1].B)==9 and len(P.B)==11
  e=Span()
  for M in S:e.add(C.rem(tuple(z for row in M for z in row)))
  assert len(e.B)==2
  I,J=list(e.B.keys())
  assert all(q[J]==(i==J) for i,q in e.B.items() if i==J)
  R0=np.asarray([P.rem([int(i==j) for i in range(d*n)]) for j in range(d*n)],dtype=np.int64)
  R0=R0[:,np.any(R0,axis=0)];assert R0.shape==(42,31);pp=3**np.arange(R0.shape[1],dtype=np.int64)
  LC,RC=chairs();planes={};cross={};N=0;bad=0;per=Counter()
  for M in F3:
    z=canon(C.rem(M),3)
    if not any(z):continue
    M=matrix(M,d,n)
    gamma=(z[I],z[J]);assert any(gamma)
    K=keys(M,LC,RC,R0,pp)
    N+=1;per[gamma]+=len(K)
    for plane,h in K.items():
       if plane not in planes:planes[plane]=(gamma,N)
       elif planes[plane][0]!=gamma:
          bad+=1
          if len(cross)<8:cross.setdefault(plane,[planes[plane],(gamma,N)])
  # Two distinct projective classes, no matter their coordinates, span E/S_1.
  out=dict(format=sh,ids=ids,mode=k,counts=H,rank3_outside_lowrank_span=N,
      quotient_planes=len(planes),class_hits=[(list(x),y) for x,y in sorted(per.items())],
      cross_events=bad,first_cross=[(list(q),t) for q,t in cross.items()],
      scope='Exact F3 for quotient planes of the mode-0 saturated pair space of the 11-term principal atom.')
  with a.output.open('x') as q:json.dump(out,q,indent=2);q.write('\n')
  print(out,flush=True)
if __name__=='__main__':main()
