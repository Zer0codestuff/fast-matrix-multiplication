"""One fixed side: price minimization by closure of annihilated coefficient-ray rowspaces."""
import json,sys,time,itertools
from pathlib import Path
from math import lcm
from flint import nmod_mat,fmpq_mat
from F123_r45_exact_singleton_atlas import spaces
from F40_cross_group_rank_substitution import cols,rows,sha,null
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F124_modular_pencil_price_floor import rowbasis,linear
from F120_exact_singleton_kill_cover import pair,matrix
p=Path(__file__).parent
def canon(V,P):
 if not V:return ()
 A,n=nmod_mat([list(t)for t in V],P).rref()
 return tuple(tuple(int(A[i,j])for j in range(A.ncols()))for i in range(n))
def rays(n,P):
 for j in range(n):
    for w in itertools.product(range(P),repeat=n-j-1):yield [0]*j+[1,*w]
def contains(A,B,P):
    if not B:return True
    if len(A)<len(B):return False
    if len(A)==len(B):return A==B
    piv=[next(j for j,w in enumerate(a)if w)for a in A]
    return all(all((u-sum(b[k]*A[i][j]for i,k in enumerate(piv)))%P==0 for j,u in enumerate(b))for b in B)
def subspace(V,P):
 return [[int(x)%P for x in w]for w in V]
def min_fixed(LL,prices,maxcrop,P):
 H={};G=[];book={};f=0
 for j,Q in enumerate(LL):
    if not Q:G.append([]);continue
    D=lcm(*(int(x.denominator)for S in Q for x in S.entries()));n=len(Q);f=Q[0].ncols();V=[S*D for S in Q];Vi=[[int(x)%P for x in S.entries()]for S in V];h=Q[0].nrows();A=V[0]
    D0=[]
    for t in rays(n,P):
       w=[sum(x*y for x,y in zip(t,s,strict=True))%P for s in zip(*Vi,strict=True)]
       H0=canon([w[i*f:(i+1)*f]for i in range(h)],P)
       if len(H0)<=maxcrop:D0.append((tuple(t),H0));H.setdefault(H0,1)
    G.append(D0)
 book=[()];visited={()};M0=[z for z in H if z]
 for z in book:
    if len(z)==maxcrop:continue
    for m in M0:
       u=canon(z+m,P)
       if len(u)<=maxcrop and u not in visited:visited.add(u);book.append(u)
       if len(book)>10000:return None
 V=[10**50]*len(prices);W=[None]*len(prices)
 for o in book:
    ranks=[]
    for j,L in enumerate(G):
       if not LL[j]:ranks.append(0);continue
       k=len(LL[j]);N=[t for t,m in L if contains(o,m,P)]
       ranks.append(k-len(canon(N,P)))
    for i,T in enumerate(prices):
       v=sum(T[j][m] for j,m in enumerate(ranks))
       if v<V[i]:V[i]=v;W[i]=dict(ranks=ranks,K=o)
 return dict(minimum=V,attaining=W,coefficient_candidates=[len(v)for v in G],annihilator_closure=len(book))
def run(r):
 F=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'];H=[z for z in F if z['source']['ordinary_orientation']==0 and len(z['source']['cut'])==r];assert H;Z=H[0]['source'];q=tuple(Z['shape']);file=Z['source'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};A=[tuple(C(V.tolist())for V in W)for W in outer_read(q,DB[file])];assert check_q(q,A);S=[next(x for x in U[0].entries()if x)for U in A];G0=Z.get('group_tags')or Z['groups'];idx=[i for i,G in enumerate(G0)if len(G)==1];T=[G0[i][0]for i in idx];NG=[G for G in G0 if len(G)>1];d=q[2];t=time.perf_counter();P=table();L,X,LB=spaces([A[k][1]for k in T],d,d-r);R,Y,RB=spaces([A[k][2].transpose()for k in T],d,d-r)
 C0=json.loads((p/f'F125-R45-MODULAR-GRASSMANN-PRICE-FLOOR-r{r}.json').read_text());Prior={(z['left'],z['right']):z for z in C0['profile_floors']};J=[];cuts=[]
 for W in H:
   a,b,lo,hi=W['params'];cuts.append([[P[tuple(sorted((a,b,k*lo+m*hi)))]for m in range(k+1)]for k in map(len,G0)])
 for (i,j),z in Prior.items():
   x,y=X[i],Y[j];mask=LB[i]|RB[j];low=z['prior'];floor=z['prices'][:];cert=[]
   if min(x.ncols(),y.ncols())!=r or all(a>b['rank']for a,b in zip(floor,H,strict=True)):
     J.append(dict(left=i,right=j,ambient_dims=z['ambient_dims'],prices=floor,prior=z['prices'],cert=cert));continue
   LL=[];side=x.ncols()==r;crop=(y.ncols() if side else x.ncols())-r;Off=[sum(cuts[k][g][1-((mask>>idx.index(g))&1)]for g in idx)for k in range(len(H))];Pc=[[cuts[k][g]for g in range(len(G0)) if len(G0[g])>1]for k in range(len(H))]
   for G in NG:
      if side:
         B=[S[k]*(A[k][1]*x) for k in G];T=[A[k][2].transpose()*y for k in G]
      else:
         B=[S[k]*(y.transpose()*A[k][2]) for k in G];T=[A[k][1]*x for k in G]
      R0=rowbasis(fmpq_mat([U.entries()for U in B]).transpose());LL.append(linear(T,R0))
   exact=None
   for P0 in (2,3,5,7,11,13,17):
      PP=min_fixed(LL,Pc,crop,P0);
      if PP is None:continue
      V=[a+b for a,b in zip(PP['minimum'],Off,strict=True)];floor=[max(a,b)for a,b in zip(floor,V,strict=True)]
      cert.append(dict(prime=P0,ambient_crop=crop,with_singletons=V,**PP));print('prime',i,j,P0,'closure',PP['annihilator_closure'],'floor',V,flush=True)
      # Optional exact lift of the modular annihilator (small signed representatives).
      for cand in PP['attaining']:
         if cand is None:continue
         U=cand['K'];N=(y if side else x).ncols()
         for shift in range(3):
            MM=fmpq_mat([[k if shift==0 or (shift==1 and k<=P0//2) or (shift==2 and k<=1) else k-P0 for k in w]for w in U]) if U else fmpq_mat(0,N)
            X0=x if side else x*null(MM);Y0=y*null(MM) if side else y
            pair0=pair(X0,Y0,r)
            if pair0 is None:continue
            u,v=pair0;M=matrix(A,u,v,G0,S);w=[m.rank()for m in M];prices=[sum(B[a]for a,B in zip(w,C,strict=True))for C in cuts]
            if exact is None or prices<exact['price']:
               K0=null(v);Gauge=fmpq_mat([l+r for l,r in zip(u.tolist(),K0.tolist(),strict=True)])
               exact=dict(prices=prices,price=prices,gauge=sha(Gauge),C_wide=list(range(r)),profile=w)
      if all(a>b['rank']for a,b in zip(floor,H,strict=True)):break
   z0=dict(left=i,right=j,ambient_dims=z['ambient_dims'],prices=floor,prior=z['prices'],side_fixed='X'if side else 'Y',cert=cert,exact_lift=exact);J.append(z0)
   print(i,j,z['ambient_dims'],z['prices'],'->',floor,'lift',[*exact['prices']]if exact else None,flush=True)
 J.sort(key=lambda t:(t['prices'],t['left'],t['right']))
 out=dict(r=r,source=file,outer_exact=(q[0]*q[1]*q[2])**2,exact_ambient_pair_count=len(J),fixtures=[dict(shape=z['actual_shape'],after=z['rank'],floor=min(v['prices'][k]for v in J),exact_same_width_only=True,prior_lit=z['old'])for k,z in enumerate(H)],profile_floors=J,seconds=time.perf_counter()-t,scope='Rigorous all-GL_Q fixed-width catalogue price lower. For cells with one fixed high side, optimize over the other side modulo p via complete closure of row spans of annihilated coefficient pencils, avoiding enumeration of high-dimensional field Grassmannian. All rational high planes yield primitive reduced planes; pairing not required mod p. A lower applies for every modular prime tested; exact lifts are replayed independently. No global rank lower.')
 (p/f'F126-R45-FIXED-SIDE-MODULAR-CLOSURE-PRICE-FLOOR-r{r}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='profile_floors'else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
