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
def finite_profiles(LL,maxcrop,P):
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
 V={}
 for o in book:
    ranks=[]
    for j,L in enumerate(G):
       if not LL[j]:ranks.append(0);continue
       k=len(LL[j]);N=[t for t,m in L if contains(o,m,P)]
       ranks.append(k-len(canon(N,P)))
    V.setdefault(tuple(ranks),o)
 return dict(profiles=V,coefficient_candidates=[len(v)for v in G],annihilator_closure=len(book))
def run(r,threshold):
 from functools import lru_cache
 F=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'];X0=F[0]['source'];q=tuple(X0['shape']);file=X0['source'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};A=[tuple(C(V.tolist())for V in W)for W in outer_read(q,DB[file])];assert check_q(q,A);S=[next(x for x in U[0].entries()if x)for U in A];G0=X0['group_tags'];idx=[i for i,G in enumerate(G0)if len(G)==1];T=[G0[i][0]for i in idx];NG=[G for G in G0 if len(G)>1];d=q[2];t=time.perf_counter();P=table();L,X,LB=spaces([A[k][1]for k in T],d,d-r);R,Y,RB=spaces([A[k][2].transpose()for k in T],d,d-r);NLOW=(0,8,14,20,26,31,37,43)
 C0=json.loads((p/f'F153a-R45-TWO-LEVEL-WIDTH-PRICE-FLOORS-r{r}.json').read_text());Prior={(z['left'],z['right']):z for z in C0['profile_floors']};J=[];cuts=[];H=C0['fixtures'];
 for W in H:
   lo,hi=W['base'],W['high']
   def price(w):return P[tuple(sorted((6,24,w)))]if 0<w<=96 else int(w>96)*10**12
   cuts.append([[price(k*lo+m*hi) for m in range(k+1)]for k in map(len,G0)])
 @lru_cache(None)
 def opt(s1,s3):
    R=[]
    for C0 in cuts:
      p0=sum(C0[i][v]for i,v in enumerate(s1)if v>=0);t0=sum(v for v in s1 if v>=0);dp={t0:p0};j=0
      for i,m in enumerate(s1):
        if m>=0:continue
        cp={}
        for g,v in dp.items():
           for u in range(s3[j],len(C0[i])):cp[g+u]=min(cp.get(g+u,10**18),v+C0[i][u])
        dp=cp;j+=1
      R.append(min((v for a,v in dp.items()if a>=NLOW[r]),default=10**18))
    return R
 for (i,j),z in Prior.items():
   x,y=X[i],Y[j];mask=LB[i]|RB[j];low=tuple(1-((mask>>idx.index(g))&1) if g in idx else -1 for g in range(len(G0)));floor=z['prices'][:];cert=[]
   if min(x.ncols(),y.ncols())!=r or all(a>=threshold for a in floor):
     J.append(dict(left=i,right=j,ambient_dims=z['ambient_dims'],prices=floor,prior=z['prices'],cert=cert));continue
   LL=[];side=x.ncols()==r;crop=(y.ncols() if side else x.ncols())-r;dim=r+crop
   for G in NG:
      if side:
         B=[S[k]*(A[k][1]*x) for k in G];T=[A[k][2].transpose()*y for k in G]
      else:
         B=[S[k]*(y.transpose()*A[k][2]) for k in G];T=[A[k][1]*x for k in G]
      R0=rowbasis(fmpq_mat([U.entries()for U in B]).transpose());LL.append(linear(T,R0))
   cc=[10**50]*len(H)
   for sel in range(1<<len(NG)):
      V=[v for i0,G in enumerate(LL) if sel>>i0&1 for M in G for v in M.tolist()];T0=fmpq_mat(V)if V else fmpq_mat(0,dim);K=null(T0);e=K.ncols()
      if e<r:continue
      X0=x if side else x*K;Y0=y*K if side else y
      if pair(X0,Y0,r) is None:continue
      LL0=[[U*K for U in G]for G in LL]
      if any(not any(any(M.entries())for M in G)for s,G in enumerate(LL0)if not (sel>>s&1)):continue
      lb=tuple(0 if sel>>s&1 else 1 for s in range(len(NG)));V0=[max(f,p)for f,p in zip(floor,opt(low,lb),strict=True)];fin=[]
      for P0 in (2,3,5,7):
        if all(a>=threshold for a in V0):break
        PP=finite_profiles(LL0,e-r,P0)
        if PP is None:continue
        best=[10**50]*len(H);at=[None]*len(H)
        for Q,K0 in PP['profiles'].items():
           V=opt(low,tuple(max(x,y)for x,y in zip(Q,lb,strict=True)))
           for k,w0 in enumerate(V):
              if w0<best[k]:best[k]=w0;at[k]=[Q,K0]
        V0=[max(a,b)for a,b in zip(V0,best,strict=True)]
        fin.append(dict(prime=P0,ambient_crop=e-r,annihilator_closure=PP['annihilator_closure'],modular_rank_profiles=len(PP['profiles']),prices=best,attaining=at))
      cc=[min(a,b)for a,b in zip(cc,V0,strict=True)]
      cert.append(dict(zero_set=sel,ambient_relative_basis=sha(K),floor=V0,primes=fin))
   z0=dict(left=i,right=j,ambient_dims=z['ambient_dims'],prices=cc,prior=z['prices'],side_fixed='X'if side else 'Y',cert=cert);J.append(z0)
   print(i,j,z['ambient_dims'],z['prices'],'->',cc,flush=True)
 J.sort(key=lambda t:(t['prices'],t['left'],t['right']))
 out=dict(r=r,source=file,outer_exact=(q[0]*q[1]*q[2])**2,exact_ambient_pair_count=len(J),fixtures=[dict(**{a:b for a,b in z.items()if a!='floor'},floor=min(v['prices'][k]for v in J))for k,z in enumerate(H)],profile_floors=J,seconds=time.perf_counter()-t,scope='Rigorous two-level grouped catalogue price lower at fixed uniform A/B for exact total widths. F143 plus F130 exact paired rank-zero strata and one-fixed-side modular coefficient closure; aggregate trace Yang lower enforced on rational channel ranks, not modulo primes. All GL_d(Q), leaf cap96. No global rank lower.')
 (p/f'F153b-R45-TWO-LEVEL-WIDTH-PRICE-FLOORS-r{r}.json').write_text(json.dumps(out,indent=2)+chr(10));print({k:v if k!='profile_floors'else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
