"""Finite exact rank-preserving common-factor group flips and recompression."""
from collections import defaultdict,Counter
from itertools import product,combinations,permutations
from flint import fmpq,fmpq_mat
from F40_cross_group_rank_substitution import cols,rows,ys,rankfactor,null
from F299_stock_268_oblique_crop_completion import merge,canonical
from F318_double_axis_crop_full_B_border_completion import put_exact
from F258_stock_arithmetic_exact_beam import get
from F395_orly74_pure_C_collision_finite_part_regroup import regroup
from F382_orly74_mixed_pole_first_saturation_jets import join,matdyad
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def tidy(T):
   C=[]
   for V in T:
      aa,u=canonical(V[0]);bb,v=canonical(V[1]);cc,w=canonical(V[2])
      if aa is not None and bb is not None and cc is not None:C.append((aa,bb,tuple(x*u*v*w for x in cc)))
   return tuple(sorted(C))
def score(T):
   H=[]
   for j in range(3):
      k=Counter(canonical(U[j])[0]for U in T);H.append(sum(v*(v-1)//2 for v in k.values()))
   return len(T),-sum(H),sum(bool(w)for U in T for V in U for w in V)
def other(H,cap):
  n=H.ncols();I=ys(H.transpose());HI=rows(H,I).inv()
  def res(w):
     v=fmpq_mat(n,1,HI*fmpq_mat(len(I),1,[w[i]for i in I]).entries()) if False else HI*fmpq_mat(len(I),1,[w[i]for i in I])
     return v.entries()if H*v==fmpq_mat(H.nrows(),1,w)else None
  return res
def propose(T):
  pools=[list(dict.fromkeys(canonical(V[k])[0]for V in T))for k in range(3)]
  counter=Counter()
  for k in range(3):
    i=(k+1)%3;j=(k+2)%3;G=defaultdict(list)
    for t,U in enumerate(T):
        a,b=canonical(U[k]);G[a].append((t,b,U[i],U[j]))
    for c,S in G.items():
       if len(S)<2:continue
       M=fmpq_mat(len(S[0][2]),len(S[0][3]))
       for u,w,L,R in S:M+=w*fmpq_mat([[x*y for y in R]for x in L])
       A,B=rankfactor(M);r=A.ncols()
       if r not in (2,3) or r<len(S):continue
       al=other(A,r);be=other(B.transpose(),r)
       as0=[v for u in pools[i]if ((v:=al(u))is not None)]
       bs0=[v for u in pools[j]if ((v:=be(u))is not None)]
       existing={v for t,w,L,R in S for v in [canonical(L)[0]]}
       existingB={v for t,w,L,R in S for v in [canonical(R)[0]]}
       V=[tuple(fmpq(x==i)for x in range(r))for i in range(r)]
       extra=V+[tuple(a+b for a,b in zip(V[i],V[j],strict=True))for i,j in combinations(range(r),2)]+[tuple(a-b for a,b in zip(V[i],V[j],strict=True))for i,j in combinations(range(r),2)]
       as0=list(dict.fromkeys([canonical(a)[0]for a in [*as0,*extra]]));bs0=list(dict.fromkeys([canonical(a)[0]for a in [*bs0,*extra]]))
       erased={u for u,w,L,R in S}
       Y=[U for t,U in enumerate(T)if t not in erased]
       seen=set()
       def fromH(H0):
          H=fmpq_mat(H0).transpose();signature=tuple(sorted(canonical(x)[0]for x in H0))
          if signature in seen:return None
          seen.add(signature)
          if not H.det():return None
          L=A*H;R=H.inv()*B
          V=[]
          for x,y in zip(L.transpose().tolist(),R.tolist(),strict=True):
              X=[None]*3;X[k]=c;X[i]=x;X[j]=y;V.append(X)
          return V
       C=[]
       for H0 in combinations(as0,r):
           V=fromH(H0)
           if V is not None:C.append((V,('independent left rays',k,tuple(erased))))
       for G0 in combinations(bs0,r):
           H=fmpq_mat(G0)
           if not H.det():continue
           V=fromH(H.inv().transpose().tolist())
           if V is not None:C.append((V,('independent right rays',k,tuple(erased))))
       for a0,b0 in product(as0,bs0):
          bc=fmpq_mat([b0]);A0=fmpq_mat([[v]for v in a0]);H0=null(bc).transpose().tolist()
          if (bc*A0)[0,0]:V=fromH([a0,*H0])
          else:
             # Make a0 one column in ker b0 and preserve b0 as a dual row
             # to a different column. Add independent basis of ker b0.
             K0=[a0]
             for R in H0:
                if fmpq_mat(K0+[R]).rank()>len(K0):K0.append(R)
             V0=next(x for x in extra if any((bc*fmpq_mat([[u]for u in x])).entries()))
             V=fromH([*K0,V0])
          if V is not None:C.append((V,('paired compatible residues',k,tuple(erased))))
       for V,m in C:yield Y+V,m
def run(path,beam,rounds):
 tt=time.perf_counter();q,T=get(path);goal=matdyad([U[0]for U in T],[U[2]for U in T])*fmpq_mat([U[1]for U in T]);best=len(T)
 key=tidy(T);front=[(score(key),key,[])];seen={key};logs=[];archives=[]
 for layer in range(rounds):
    R=[];ct=Counter()
    for _,Q,hist in front:
       for V,m in propose(Q):
          k=tidy(V)
          if k in seen:continue
          seen.add(k);ct['fresh']+=1
          X=regroup(V,(0,1,2))
          Y=tidy(X);s=score(Y);ct[f'rank {s[0]}']+=1
          if Y!=k and Y in seen:continue
          seen.add(Y)
          R.append((s,Y,[*hist,m]))
          if s[0]<best:
             assert matdyad([U[0]for U in X],[U[2]for U in X])*fmpq_mat([U[1]for U in X])==goal
             best=s[0];file=f'2x6x8_m{best}_Q_F396-collision-packet-flip-{len(archives)}.txt.gz';sha=put_exact(q,X,file)
             archives.append(dict(file=file,sha=sha,rank_bound=best,steps=[*hist,m]));print('FOUND',archives[-1],time.perf_counter()-tt,flush=True)
    R.sort(key=lambda t:t[0]);front=R[:beam]
    log=dict(layer=layer,counts=ct,best_score=front[0][0]if front else None,states=len(seen),seconds=time.perf_counter()-tt)
    logs.append(log);print(log,flush=True)
    (p/'F396-ORLY74-COLLISION-PACKET-FLIP-BEAM.json').write_text(json.dumps(dict(source=path,beam=beam,rounds=rounds,records=logs,archives=archives,scope='Finite exact 2/3-term repeated-factor groups, paired basis changes on known projective term rays and small coordinate menu.'),separators=(',',':'))+'\n')
    if not front:break
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
