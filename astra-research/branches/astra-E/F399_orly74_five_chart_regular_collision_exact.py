"""Global fixed-row-space and projective collision consequences for the five-chart."""
from collections import Counter
from itertools import product,combinations
from flint import fmpq,fmpq_mpoly_ctx,fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def strip(w,d):
 if not w:return w
 while w.total_degree()>0:
   g=w.gcd(d)
   if g.total_degree()==0:return w
   w=w//g
 return w
def run(path,pole):
 tt=time.perf_counter();J=json.loads((p/path).read_text());K=json.loads((p/J['source']).read_text());q,T=get(J['raw'])
 n=len(T);a,b,c=[len(U)for U in T[0]];C0=[U[2]for U in T]
 R=fmpq_mpoly_ctx.get(('x','y'))
 cv=lambda H:R.from_dict({(i,j):fmpq(w)for i,j,w in H});Z=R.constant(0)
 den=cv(K['denominator']);base=den*cv(J['denominator'])
 if pole:
    M=json.loads((p/pole).read_text())
    for U,e in M['known_base_pole_factors']:base=base*cv(U)//base.gcd(cv(U))
 braw=[list(map(cv,K['numerators'][n*a+g*b:n*a+(g+1)*b]))for g in range(n)]
 S=J['C_shift_slots'];L=sum(S,[]);outs=[g for g in range(n)if g not in set(L)]
 Zb=[]
 for g in L:
     V=[W.to_dict()for W in braw[g]]
     mon=sorted({u for W in V for u in W})
     Zb.extend([[W.get(u,0)for W in V]for u in mon])
 H=fmpq_mat(Zb);I=ys(H.transpose());G=rows(H,I);F=null(G)
 print('right orbit span over Q',G.nrows(),time.perf_counter()-tt,flush=True)
 O=dict(source=path,ambient_B_core_rowspan=G.nrows())
 if G.nrows()==11:
    bdet=[];bpending=[]
    for g in outs:
       V=[sum((w*v for w,v in zip(braw[g],U,strict=True)if w and v),Z)for U in F.transpose().tolist()]
       if any(w and strip(w,base).total_degree()==0 for w in V):bdet.append(g)
       else:bpending.append([g,[str(strip(w,base))for w in V if w]])
    O.update(B_rows_globally_outside=bdet,B_pending=bpending)
    print('outside B all x,y',len(bdet),'pending',len(bpending),time.perf_counter()-tt,flush=True)
 ar=[list(map(cv,K['numerators'][g*a:(g+1)*a]))for g in range(n)];Sp=[]
 for U in ar:
   G=next(w for w in U if w)
   for w in U:
      if w:G=G.gcd(w)
      if G.total_degree()==0:break
   Sp.append([w//G for w in U])
 # Fixed C collision triples at each of the only possible finite walls.
 walls=[(0,[1,25,56]),(1,[2,26,57]),(2,[0,28,59])]
 obs=[]
 for k,ids in walls:
    M=[Sp[g]for g in ids]
    minors=[]
    for r,s,t in combinations(range(a),3):
       a0,b0,c0=M[0][r],M[0][s],M[0][t];d,e,f=M[1][r],M[1][s],M[1][t];g,h,i=M[2][r],M[2][s],M[2][t]
       P=a0*(e*i-f*h)-b0*(d*i-f*g)+c0*(d*h-e*g)
       if P:minors.append(str(P))
    obs.append(dict(wall_control=k,blocked_by_dependent_A_triple=not minors,A_triple=ids,nonzero_A_minors=len(minors)))
 O['C_collision_walls']=obs;print(obs,time.perf_counter()-tt,flush=True)
 # First exact A collision exclusion: if any projective minor becomes a
 # nonzero constant after saturation by known poles, that pair cannot collide.
 cnt=Counter();pending=[]
 for i,j in combinations(range(n),2):
    Q=[]
    for r,s in combinations(range(a),2):
       w=Sp[i][r]*Sp[j][s]-Sp[i][s]*Sp[j][r]
       if not w:continue
       v=strip(w,base)
       if v.total_degree()==0:cnt['regular impossible by unit minor']+=1;break
       Q.append(v)
    else:
       if not Q:cnt['identical projective rows']+=1;pending.append(dict(pair=[i,j],equations=[]));continue
       V={str(u/u.to_dict()[min(u.to_dict())]):u for u in Q}
       G=None
       for u in V.values():
          G=u if G is None else G.gcd(u)
          if G.total_degree()==0:break
       pending.append(dict(pair=[i,j],equations=list(V),gcd=str(G)))
 O.update(A_collision_counts=cnt,A_collision_pending=pending,seconds=time.perf_counter()-tt)
 (p/'F399-ORLY74-FIVE-CHART-REGULAR-COLLISION-STRUCTURE.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
 print('A pair screen',cnt,'residual',len(pending),time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
