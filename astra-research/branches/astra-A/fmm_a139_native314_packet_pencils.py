"""Small connected packets of the actual integral 314 scheme and exact integer pencil rewrites."""
from fmm_a133_native314_mixed_donor import *
from fmm_a74_integral_pencil_pairs import solve as pencil_solve,candidates,inter
from fmm_a105_fixed_chart_reconstruction import np
def components(U):
    L=[defaultdict(list) for _ in range(3)]
    for i,u in enumerate(U):
       for k,x in enumerate(u):L[k][x].append(i)
    E=defaultdict(set)
    for k,H in enumerate(L):
       for h in H.values():
          if len(h)>1:
             for i in h:E[i].update(h)
    S={};Q=[]
    for i,u in enumerate(U):
       if i in S:continue
       v={i};w={i}
       while w:
          w=set().union(*(E[j] for j in w))-v;v|=w
       e=tuple(sorted(v));Q.append(e)
       for j in v:S[j]=e
    return Q
def detsplit(A):
    return
def try_packet(T,I):
    Y,A=mk_compact(T,I);D=list(map(len,Y));rows=[]
    for k in range(3):
       # Already-trivial upper bound cannot beat unless the slice decomposition can share a pair.
       c=find_basis(A,k,15)
       V,Q=pencil_solve(Y,A,c)
       if len(V)<len(I):
          assert all(x.denominator==1 for t in V for v in t for x in v)
          return D,len(V),Q,V
       rows.append(Q)
    return D,min(q['new_slice_sum'] for q in rows),rows,None
def rank_base(V,ids,k):
    return Span(V[i][k] for i in ids)
def main():
  import sys
  src,out=map(Path,sys.argv[1:]);sh,T=data(src);U,Q,S=old_terms(T)
  C=components(U);print('component sizes',sorted(Counter(map(len,C)).items()),flush=True)
  W=[]
  for I in C:
     if len(I)>=3 and len(I)<=14:W.append(I)
  S0={I:[list(rank_base(U,I,k).B.values()) for k in range(3)] for I in C}
  candidates=[]
  for I,J in combinations(C,2):
     if len(I)+len(J)<4 or len(I)+len(J)>14:continue
     a=tuple(len(S0[I][k])+len(S0[J][k])-rankp([*S0[I][k],*S0[J][k]],3) for k in range(3))
     if not any(a):continue
     D=[len(S0[I][k])+len(S0[J][k])-a[k] for k in range(3)]
     X=min(x*y for x,y in combinations(D,2));s=len(I)+len(J)
     if X>s+4:continue
     candidates.append((X-s,-sum(a),I,J))
  candidates.sort()
  start=time.monotonic();L=[];found=None
  for I in W+[tuple(sorted(I+J)) for _,_,I,J in candidates][:40]:
     if time.monotonic()-start>75:break
     D,r,Q,V=try_packet(T,I);L.append(dict(ids=I,compact=D,old=len(I),integral_rank_upper=r,method=Q))
     print(I,D,r,len(I),flush=True)
     if V is not None:
         found=out.with_name(out.stem+'-FULL-scheme.json');render(sh,[t for i,t in enumerate(T) if i not in I]+V,found);break
  with out.open('x') as q:json.dump(dict(format=sh,rank=len(T),component_hist=Counter(map(len,C)),
     components_at_least_three=[v for v in C if len(v)>=3],possible_pairs=len(candidates),tested=L,
     full_scheme=str(found) if found else None),q,indent=2);q.write('\n')
if __name__=='__main__':main()
