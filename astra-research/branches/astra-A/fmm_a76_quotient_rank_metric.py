"""Rank-metric barrier for every E+L, by circuits of outside rank-one lines in L."""
from fmm_a75_ranktwo_secant_frontier import *

def scan(E,A,block=1024):
    V=Span(E);assert len(E)==len(V.B)
    Y=[tuple(z for row in M for z in row) for M in A]
    assert all(not any(V.rem(y)) for y in Y)
    d,n=len(A[0]),len(A[0][0]);lim=min(d,n);Q=np.asarray(E,dtype=np.int64)
    B=[Span() for _ in range(lim+1)];H=Counter();N=0;g=projvec(len(E),3)
    while Z:=list(islice(g,block)):
       X=(np.asarray(Z,dtype=np.int64)@Q)%3
       K=batch_rank(X.reshape(-1,d,n),3)
       for r in range(1,lim+1):
         J=np.flatnonzero(K==r)
         H[r]+=len(J)
         if len(B[r].B)==len(E):continue
         for k in J:
           B[r].add(Z[k])
           if len(B[r].B)==len(E):break
       N+=len(Z)
    assert sum(H.values())==(3**len(E)-1)//2==N
    U=[];E0=Span()
    for r in range(1,lim+1):
       G=[tuple(sum(a*b for a,b in zip(w,c))%3 for c in zip(*E)) for w in B[r].B.values()]
       for w in G:E0.add(w)
       R=rankp([*E0.B.values(),*Y],3)-len(E0.B)
       U.append(dict(rank=r,exact_rank_count=H[r],rank_le_span=len(E0.B),
                     tensor_deficit=R,residue_witness=next((list(x) for x in Y if any(E0.rem(x))),None)))
    assert U[-1]['tensor_deficit']==0
    return U

def direct_segre(E,A):
    d,n=len(A[0]),len(A[0][0]);B=Span(E);J=Span();N=0
    # No tensor enumeration on the small inside space: enumerate arbitrary
    # factors and independently test membership by all fixed-space equations.
    Q0=[tuple(int(i==j) for i in range(d*n)) for j in range(d*n)]
    # For B.rem(x), linearity gives an ambient quotient matrix.
    R=np.asarray([B.rem(e) for e in Q0],dtype=np.int16).reshape(d,n,d*n)
    RH=np.any(R,axis=(0,1));R=R[:,:,RH]
    U=np.asarray(list(projvec(n,3)),dtype=np.int16)
    for b in projvec(d,3):
       C=np.asarray(b,dtype=np.int16)@R.reshape(d,-1)
       L=np.flatnonzero(np.all((U@C.reshape(n,-1))%3==0,axis=1));N+=len(L)
       for j in L:J.add(tuple(x*y%3 for x in b for y in U[j]))
    return dict(lines=N,span=len(J.B))

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('blocks',type=Path);p.add_argument('output',type=Path)
  p.add_argument('--atom',type=int,required=True);p.add_argument('--modes',type=int,nargs='+',default=(0,1,2))
  p.add_argument('--audit',action='store_true');a=p.parse_args()
  sh,T=data(a.input);D=json.loads(a.blocks.read_bytes());B=next(x for x in D['optimal_relaxed_partition'] if x['dirty_size']==a.atom)
  ids=B['ids'];Y,A=mk_compact(T,ids);rows=[]
  for k in a.modes:
      E=chart(T,Y,ids,k);S=rot(A,k);R=scan(E,S)
      Au=direct_segre(E,S) if a.audit else None
      if Au:assert Au==dict(lines=R[0]['exact_rank_count'],span=R[0]['rank_le_span'])
      g=next(y['rank'] for y in R if y['tensor_deficit']==0)-1
      item=dict(mode=k,min_extension_dimension=g,outside_rank_one_terms=g+R[0]['tensor_deficit'],metric=R,audit=Au)
      rows.append(item)
      print(a.atom,k,[(z['rank'],z['exact_rank_count'],z['rank_le_span'],z['tensor_deficit']) for z in R],
            'expansion and outside floors',g,item['outside_rank_one_terms'],flush=True)
  with a.output.open('x') as q:json.dump(dict(format=sh,rank=len(T),atom=a.atom,ids=ids,
      input_sha256=hashlib.sha256(a.input.read_bytes()).hexdigest(),results=rows,
      scope='Exact over F3: a quotient circuit with <=g+1 outside rank-one products induces a matrix of rank<=g+1 in the base space.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
