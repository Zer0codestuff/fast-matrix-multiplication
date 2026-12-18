"""Joint choice of seven low-rank slices and three integral rank-one sharing pairs."""
from fmm_a76_quotient_rank_metric import *
from fmm_a74_integral_pencil_pairs import greedy_pair,solve as make
from collections import Counter

def vector_scan(A,k):
    S=np.asarray(rot(A,k),dtype=np.int64);m,n,p=S.shape;L=[];Q=[]
    def words():
       for x in product(range(-2,3),repeat=m):
          if not any(x) or next(z for z in x if z)<1 or gcd(*x)!=1:continue
          yield x
    g=words();stat=Counter()
    while fac:=list(islice(g,1024)):
       V=np.asarray(fac,dtype=np.int64);M=(V@S.reshape(m,-1)).reshape(-1,n,p)
       K=batch_rank(M%251,251)
       for i,r in enumerate(K):
          if r>2:continue
          X=M[i].tolist();z=rk_mat(X)
          if z>2:continue
          L.append((fac[i],z));stat[z]+=1
    for v,z in sorted(L,key=lambda s:(s[1],sum(abs(x) for x in s[0]),sum(x!=0 for x in s[0]),s[0])):
       L0=(np.asarray(v,dtype=np.int64)@S.reshape(m,-1)).reshape(n,p).tolist()
       g,B,C=smith(L0);assert len(g)==z
       Q.append((v,z,L0,B,C))
    return Q,dict(stat)
def pairgraph(Q,stime):
    G=[];reject=Counter();examples=[]
    for i,j in combinations(range(len(Q)),2):
       x,a,A,B,C=Q[i];y,b,D,E,F0=Q[j]
       if rankp([x,y],251)!=2:continue
       if rankp([*B,*E],251)==a+b or rankp([*C,*F0],251)==a+b:
          reject['outside']+=1;continue
       S,X,Y=greedy_pair([r[:] for r in A],[r[:] for r in D])
       if S:G.append((i,j,len(S)));reject['gains']+=1
       else:reject['exact_obstruction_or_scan']+=1
       if time.monotonic()-stime>95:raise TimeoutError('Graph build over 95s; decrease vector range')
    return G,dict(reject)
def join(V,E,d):
    vv=[x[0] for x in V];base=[x[1] for x in V]
    count=Counter();best=(100,None,None);seen={};start=time.monotonic()
    if rankp(vv,251)<d:return best,dict(inadequate_slice_span=rankp(vv,251))
    E=sorted(E,key=lambda w:(base[w[0]]+base[w[1]]-w[2],-w[2],sum(abs(q) for i in w[:2] for q in vv[i]),w))
    def weights(Q,r):
       W=[i for e in Q for i in e[:2]]+list(r);B=[vv[i] for i in W]
       assert len(W)==d
       if rankp(B,251)!=d:count['dependent_complete']+=1;return
       score=sum(base[i] for i in W)-sum(e[2] for e in Q)
       if score>=best[0]:return
       D=det(B)
       if abs(D)!=1:count['nonunit']+=1;return
       return score,Q,r
    def fill(Q,W,free=0,r=()):
       nonlocal best
       z=len(W)
       if time.monotonic()-start>20:return False
       if sum(base[i] for i in W)-sum(e[2] for e in Q)+(d-z)*min(base)>=best[0]:return False
       if z==d:
          trial=weights(Q,r)
          if trial:best=trial
          return bool(best[0]<=11)
       for i in range(free,len(V)):
           if i in W:continue
           if rankp([vv[j] for j in (*W,i)],251)!=z+1:continue
           if fill(Q,(*W,i),i+1,(*r,i)):return True
       return False
    def walk(e0,Q,W):
       if time.monotonic()-start>20:return False
       z=len(W)
       for j in range(e0,len(E)):
          x,y,g=E[j]
          if x in W or y in W:continue
          H=(*W,x,y)
          if rankp([vv[i] for i in H],251)!=z+2:continue
          if walk(j+1,Q+(E[j],),H):return True
       # If the theoretical cost cannot beat best, do not list completions.
       lower=sum(base[i] for i in W)-sum(e[2] for e in Q)+(d-z)*min(base)
       if lower>=best[0]:return False
       count['matching_expanded']+=1
       return fill(Q,W)
    walk(0,(),())
    return best,dict(count)
def main():
  import sys
  src,pr,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(R for R in P['all_zero_sum_blocks'] if len(R)==11)
  U,A=mk_compact(T,ids);start=time.monotonic();R=[]
  for k in (1,0,2):
     Q,stat=vector_scan(A,k)
     if not Q:continue
     E,scan=pairgraph(Q,start);print(k,len(Q),stat,len(E),flush=True)
     B,C=join(Q,E,len(U[k]))
     row=dict(mode=k,count=len(Q),rank_counts=stat,edge_count=len(E),edge_details=scan,matroid_scan=C,joint_estimate=B[0])
     if B[1] is not None:
         W=[i for e in B[1] for i in e[:2]]+list(B[2]);basis=[Q[i][0] for i in W]
         chart=dict(mode=k,integer_basis=basis,integer_slice_sum=sum(Q[i][1] for i in W))
         L,z=make(U,A,chart);assert len(L)<=B[0]
         row['matched_chart']=z;row['basis']=basis
         if len(L)<=11:
            fname=out.with_name(out.stem+'-FULL-scheme.json');render(sh,[t for i,t in enumerate(T) if i not in ids]+L,fname)
            row['explicit_scheme']=str(fname)
     R.append(row);print(row,flush=True)
     if row.get('explicit_scheme'):break
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,rows=R,
    coverage='All primitive degree-one slice coordinates with magnitudes <=2, exact rank <=2; constructive pair sharing with integer coefficients, plus joint unimodular search.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
