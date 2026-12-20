"""Exact simultaneous rank-drop tests for a two-dimensional stock hidden channel."""
from collections import defaultdict,Counter
from itertools import product,combinations
from fractions import Fraction
from flint import fmpq,fmpq_poly,fmpq_mat
from F299_stock_268_oblique_crop_completion import pull,boards,canonical,merge
from F304_stock_cropped_grouped_channels_before_fill import grouped
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null,try_column
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack
from F68_block_channel_transfer_scout import check_q
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod
import json,time,sys

def vsub(a,b):return [x-y for x,y in zip(a,b,strict=True)]
def vadd(a,b):return [x+y for x,y in zip(a,b,strict=True)]
def vmul(x,b):return [x*y for y in b]
def left(a,M):return (fmpq_mat([a])*M).tolist()[0]
def colmat(cols):return fmpq_mat(list(zip(*cols,strict=True)))
def lin(M,b):
    if not M.ncols():return []if not any(b)else None
    r=try_column(M,fmpq_mat([[x]for x in b]))
    if r is None:return None
    D=dict(r);return [D.get(i,fmpq(0))for i in range(M.ncols())]
def run(name):
   tt=time.perf_counter();q,T=get(name);q,U=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in W))for W in T]);T=unpack(q,U)
   b=next(R for R in boards(T,q,1,1)if R[1][0][0] and not any(R[1][0][1:]));Q,W,H,A=pull(T,q,1,1,b[1],b[2]);L,R=grouped(W,H[1],1,0);H0=fmpq_mat(R);I=ys(H0);assert len(I)==2
   RankH=cols(H0,I).tolist();V=[W0[1]for W0 in L];G=defaultdict(list)
   for i,U in enumerate(L):G[tuple(U[0])].append(i)
   S=[];B=[];Z=[]
   for J in G.values():
      if len(J)==1:
         k=J[0];h=RankH[k]
         if any(h):S.append((J,h,vmul(-1,V[k]),None))
         continue
      assert len(J)==2
      h=[RankH[k]for k in J];v=[V[k]for k in J];H0=fmpq_mat(h)
      if H0.rank()==2:
         B.append((J,-H0.inv()*fmpq_mat(v)))
      elif H0.rank()==1:
         if not any(h[0]):h=h[::-1];v=v[::-1]
         i=next(i for i,w in enumerate(h[0])if w);s=h[1][i]/h[0][i];z=vsub(v[1],vmul(s,v[0]));assert any(z)
         Z.append((J,h[0],vmul(-1,v[0]),z))
      else:assert fmpq_mat(v).rank()==2
   print('graph census',len(L),len(S),len(B),len(Z),time.perf_counter()-tt,flush=True)
   C=S+Z;out=[];best=74;seen=set();cases=Counter();pr=65521
   Vmod=[[rational_mod(w,pr)for w in W]for W in V];Hmod=[[rational_mod(w,pr)for w in W]for W in RankH]
   def offer(F,tag):
      nonlocal best
      sig=tuple(F.entries())
      if sig in seen:return
      seen.add(sig);cases[tag[0]]+=1
      try:
        u0,u1=[[rational_mod(w,pr)for w in W]for W in F.tolist()]
        r0=0
        for L0 in G.values():
          p0=[]
          for i in L0:
             a,b=Hmod[i];w=[(x+a*u+b*v)%pr for x,u,v in zip(Vmod[i],u0,u1,strict=True)]
             if any(w):p0.append(w)
          if len(p0)<=1:r0+=len(p0)
          else:
             j=next(j for j,w in enumerate(p0[0])if w);a,b=p0[0][j],p0[1][j]
             r0+=1+any((a*w-b*v)%pr for v,w in zip(*p0,strict=True))
        if r0>=best:return
      except ValueError:pass
      W=[[U[0],vadd(U[1],left(h,F)),U[2]]for U,h in zip(L,RankH,strict=True)]
      R0,n=merge(W);rank=len(R0)
      if rank>74:return
      if rank<best:
         Q0,Y=pack(Q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(A)if w}for A in U))for U in R0]);assert rank==len(Y)and check_q(Q0,unpack(Q0,Y))
         fn=p/f'2x6x8_m{rank}_Q_F315-triple-graph-meet.txt.gz';h0=put(fn,Q0,rank,iter(Y));best=rank
         rec=dict(rank=rank,tag=tag,archive=fn.name,raw_sha=h0,completion=[[str(w)for w in A]for A in F.tolist()],hidden_cols=I,gauge=[[str(w)for w in A]for A in A.tolist()])
         out.append(rec);print('FOUND',rec,time.perf_counter()-tt,flush=True)
   for J,F in B:offer(F,('whole group',J))
   for (J,F),(K,Y) in combinations(B,2):
     Delta=F-Y
     for P,w,z,U in C:
        # Distinct incidence lines: write w=h+(w-h) and solve in h.
        mats=Delta.transpose().tolist()
        M=fmpq_mat([l+([-u]if U is not None else [])for l,u in zip(mats,U or [0]*len(z),strict=True)])
        T=lin(M,vsub(z,left(w,Y)))
        if T is not None:
           N=null(M)
           for h in [T]+[vadd(T,[N[i,j]for i in range(N.nrows())])for j in range(N.ncols())]:
              a=h[:2];b=vsub(w,a);H=fmpq_mat([a,b])
              if H.det():offer(H.inv()*fmpq_mat([left(a,F),left(b,Y)]),('two graph rank drops plus constraint, distinct lines',J,K,P));break
        # Same incidence line must be in left kernel of F-Y.
        E=null(Delta.transpose())
        for i in range(E.ncols()):
           h=[E[j,i]for j in range(2)];v0=left(h,F);H=fmpq_mat([h,w])
           if H.det():offer(H.inv()*fmpq_mat([v0,z]),('two graph rank drops plus constraint, common line',J,K,P))
           else:
              k=next(i for i,v in enumerate(h)if v);r=w[k]/h[k];z0=vsub(vmul(r,v0),z)
              if U is None and not any(z0) or U is not None and lin(colmat([U]),z0)is not None:
                 u=[1,0]if h[1]else[0,1];offer(fmpq_mat([h,u]).inv()*fmpq_mat([v0,left(u,F)]),('two graph drops with collinear constraint',J,K,P))
   for c,d in combinations(C,2):
      J,h,a,U=c;K,w,b,V0=d;H0=fmpq_mat([h,w])   
      if H0.det():
        F=H0.inv()*fmpq_mat([a,b]);offer(F,('two fixed constraints',J,K))
        if U is not None and V0 is not None:continue
        L0=H0.inv()*fmpq_mat([U or [0]*len(a),V0 or [0]*len(b)])
        if not any(L0.entries()):continue
        for L1,M in B:
           R0=F-M;Z=fmpq_poly()
           for i,j in combinations(range(R0.ncols()),2):
              E=fmpq_poly([R0[0,i],L0[0,i]])*fmpq_poly([R0[1,j],L0[1,j]])-fmpq_poly([R0[1,i],L0[1,i]])*fmpq_poly([R0[0,j],L0[0,j]])
              if E:Z=Z.gcd(E)if Z else E
              if Z and Z.degree()==0:break
           for t in [a0 for a0,m in Z.roots()]if Z else (0,1,-1):offer(F+t*L0,('two constraints plus graph polynomial',J,K,L1,str(t)))
      else:
        j=next(j for j,v in enumerate(h)if v);s=w[j]/h[j]
        if U is not None and V0 is not None:continue
        if U is None and V0 is None:
           if vmul(s,a)!=b:continue
           z=a
        elif U is not None:
           x=lin(colmat([vmul(s,U)]),vsub(b,vmul(s,a)))
           if x is None:continue
           z=vadd(a,vmul(x[0],U))
        else:
           x=lin(colmat([V0]),vsub(vmul(s,a),b))
           if x is None:continue
           z=a
        w0=[1,0]if h[1]else[0,1]
        for J0,M in B:
           F=fmpq_mat([h,w0]).inv()*fmpq_mat([z,left(w0,M)]);offer(F,('two collinear constraints plus graph',J,K,J0))
   (p/'F315-ORLY85-EXACT-TWO-HIDDEN-CHANNEL-GRAPH-MEETS.json').write_text(json.dumps(dict(records=out,exact_best=best,checked=cases,competing_graph_counts=[len(S),len(B),len(Z)],seconds=time.perf_counter()-tt,
    scope='Analytic exact pair/triple drop conditions on the strongest alpha=e0 crop, including arbitrary projective rank-one relations within its two-channel groups. Fixed source and anchor; modular rank screens for same-A grouping only, no global obstruction.'),indent=2)+'\n')
   print('complete',best,cases,time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1])
