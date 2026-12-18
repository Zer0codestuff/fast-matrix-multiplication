"""Find the first relaxed cross-axis tangent radius, retaining exact duals and rank counts."""
from fmm_a124_multi_axis_second_order import *
def main():
  import sys
  src,pr,out=map(Path,sys.argv[1:4]);n=int(sys.argv[4]) if len(sys.argv)>4 else 35
  maxr=int(sys.argv[5]) if len(sys.argv)>5 else 3;cap=int(sys.argv[6]) if len(sys.argv)>6 else 65
  sh,T=data(src);P=json.loads(pr.read_bytes());ids=next(v for v in P['all_zero_sum_blocks'] if len(v)==n)
  U,A=mk_compact(T,ids)
  V=[[coord(U[k],primitive(T[i][k])[0]) for k in range(3)] for i in ids]
  V=[[tuple(map(int,x)) for x in t] for t in V];A=np.asarray(A,dtype=np.int64)
  rows=[];start=time.monotonic()
  for k in range(2,maxr+1):
     if time.monotonic()-start>=cap:break
     H=Counter();pos=[];sample=None;count=0;worst=0
     for I in combinations(range(n),k):
        if time.monotonic()-start>=cap:break
        ok,r,d,w=solve(V,A,I,False);count+=1
        H[r,ok]+=1
        if ok:pos.append([ids[i] for i in I])
        elif not sample or r>worst:
            _,_,_,w=solve(V,A,I,True);assert w
            sample=dict(slots=[ids[i] for i in I],rank=r,quotient_dims=d,dual=w)
            worst=r
     from math import comb
     Q=dict(radius=k,checked=count,complete=count==comb(n,k),positive_count=len(pos),
       positive_slots=pos,rank_histogram=sorted([r,ok,c] for (r,ok),c in H.items()),sample_dual=sample)
     print(k,count,Q['complete'],len(pos),pos[:8],flush=True);rows.append(Q)
     if pos:break
  with out.open('x') as q:json.dump(dict(format=sh,ids=ids,checks=rows,
     scope='Relaxed second osculating variations in each exceptional slot. Histories marked incomplete do not prove a global negative.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
