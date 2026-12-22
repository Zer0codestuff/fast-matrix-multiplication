"""Exact width-preserving two-bank rebases that expose a genuine second
common factor and hence an actual product merge. No free factor guessed."""
from pathlib import Path
import itertools as it,json,random,time,collections as co
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,outer
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import matrix_decomp,tensor,shorten,canon
def lin(*X):
 T={}
 for x,q in X:m.add(T,x,q)
 return T
def inter(U,V):
 p,_=dependencies(U+V,m.P)
 if len(p)==len(U)+len(V):return []
 _,ee=dependencies(U+V);H=[]
 for e in ee:
    W={}
    for i,z in e.items():
       if i<len(U):m.add(W,U[i],z)
    if W:H.append(dict(m.ray(W)))
 return list(pivots(H).values())
def points(U):
 R=[dict(m.ray(W))for W in U]
 for x,y in it.combinations(U,2):
    for a in (Q(1),Q(-1),Q(2)):
        Z=lin((x,1),(y,a))
        if Z:R.append(dict(m.ray(Z)))
 return R
def pairsum(U,V):
 return sum(u*V.get(i,0)for i,u in U.items())
def factor_group(S,h,g,I):
 k=3-h-g;L=dict(m.ray(S[I[0]][g]));j=min(L)
 X=[S[i][h]for i in I];Y=[lin((S[i][k],S[i][g][j]))for i in I]
 if len(pivots(X))!=len(I)or len(pivots(Y))!=len(I):return
 return dict(h=h,g=g,k=k,I=I,L=L,X=X,Y=Y)
def compatible(A,W,Z):
 u=coordinate_target(A['X'],W);v=coordinate_target(A['Y'],Z)
 return None if u is None or v is None or not pairsum(u,v) else 1/pairsum(u,v)
def actual(A,W,Z,t):
 h,g,k=A['h'],A['g'],A['k'];D=co.defaultdict(dict)
 for X,Y in zip(A['X'],A['Y']):
    for i,x in X.items():m.add(D[i],Y,x)
 for i,w in W.items():m.add(D[i],Z,-t*w)
 K=matrix_decomp({i:Z for i,Z in D.items()if Z})
 assert len(K)==len(A['I'])-1
 V=[]
 for U,T in [*K,(W,lin((Z,t)))]:
    A0=[None]*3;A0[h]=U;A0[g]=A['L'];A0[k]=T;V.append(A0)
 return V
def groups(S):
 V=[[]for _ in range(3)]
 for g in range(3):
    K=co.defaultdict(list)
    for i,F in enumerate(S):K[m.ray(F[g])].append(i)
    for I in K.values():
       for h in range(3):
          if h==g:continue
          k0=factor_group(S,h,g,tuple(I))
          if k0:V[h].append(k0)
 return V
def find(S,hot,limit):
 T=groups(S);n=0;counts=co.Counter()
 for h,A0 in enumerate(T):
    A=[(q,q['I'][0]<0 or any(i in hot for i in q['I']))for q in A0]
    for (U,f),(V,g)in it.combinations(A,2):
       if not(f or g)or len(U['I'])+len(V['I'])<=2 or set(U['I'])&set(V['I']):continue
       if time.monotonic()>limit:return None,counts
       counts['bank_pairs']+=1
       W=inter(U['X'],V['X'])
       if not W:continue
       counts['first_contacts']+=1
       C=[]
       if U['g']==V['g']:
          Y=inter(U['Y'],V['Y'])
          for p,q in it.product(points(W),points(Y)):
             a=compatible(U,p,q);b=compatible(V,p,q)
             if a is not None and b is not None:C.append((p,q,a,q,b))
       else:
          for p in points(W):
             a=compatible(U,p,V['L'])
             if a is not None:
                for q in V['Y']:
                   b=compatible(V,p,q)
                   if b is not None:C.append((p,V['L'],a,q,b));break
             b=compatible(V,p,U['L'])
             if b is not None:
                for q in U['Y']:
                   a=compatible(U,p,q)
                   if a is not None:C.append((p,q,a,U['L'],b));break
       if not C:continue
       p,x,u,y,v=C[0];A1=actual(U,p,x,u);B1=actual(V,p,y,v)
       P=A1[-1];Q0=B1[-1];hit=[j for j in range(3)if m.ray(P[j])==m.ray(Q0[j])]
       assert len(hit)>=2
       L=canon([*A1,*B1])
       if len(L)==len(A1)+len(B1)-1 and len(hit)>=2:
          # Canon merges only all-three agreements; two agree is a true linear free-leg merge.
          pass
       if len(hit)==2:
          j=next(k for k in range(3)if k not in hit);a=Q(1)
          for k in hit:
             q=min(P[k]);a*=Q0[k][q]/P[k][q]
          A0=[W.copy()for W in P];m.add(A0[j],Q0[j],a)
          L=[*A1[:-1],*B1[:-1]]+([A0]if all(A0)else [])
       assert tensor(L)==tensor([S[i]for i in (*U['I'],*V['I'])]) and len(L)<len(A1)+len(B1)
       J=set(U['I'])|set(V['I'])
       V0=[X for i,X in enumerate(S)if i not in J]+L
       info=dict(axis=h,group1=U['I'],group2=V['I'],shared=hit,
          W=[[k,str(q)]for k,q in p.items()],factor1=[[k,str(q)]for k,q in x.items()],factor2=[[k,str(q)]for k,q in y.items()],reduction=len(S)-len(V0))
       return (V0,info),counts
 return None,counts
def main():
 t0=time.monotonic();_,B=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 FF=sorted(Path('.').glob('FMM-A1731-reciprocal-two-plus-coverage*-r*.json'))
 N={tuple(m.ray(W)for W in X)for X in B};T=tensor(B);R=[];best=153
 for s,fn in enumerate(FF):
    _,S=read(fn);assert tensor(S)==T
    path=[];tally=co.Counter()
    for _ in range(4):
       hot={i for i,X in enumerate(S)if tuple(m.ray(W)for W in X)not in N}
       V,Z=find(S,hot,t0+112);tally.update(Z)
       if V is None:break
       S,info=V;S=shorten(S);assert tensor(S)==T and m.brent(S)==36**3
       path.append(info)
       m.dump_tape(f'FMM-A1765-paired-interface-seed{s}-step{len(path)}-r{len(S)}.json',S,dict(origin=str(fn),steps=path.copy()))
       best=min(best,len(S));print('merge',fn,'new exact width',len(S),info,flush=True)
       if len(S)<153:break
    print(fn,'end',len(S),dict(tally),flush=True);R.append(dict(file=str(fn),width=len(S),steps=path,tally=tally))
    if best<153 or time.monotonic()-t0>112:break
 with Path('FMM-A1765-paired-interface-exposure-oracle-result.json').open('x')as file:json.dump(dict(best=best,results=R),file,indent=2)
if __name__=='__main__':main()
