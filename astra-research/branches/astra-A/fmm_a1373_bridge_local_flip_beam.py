"""Guided, bounded flip-only exposure search on exact six-product double-plus bridge seeds."""
import itertools as it,json,collections as co,gzip,time,heapq,random
from pathlib import Path
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1371_realize_connected_contact_cascade import flip,action
from fmm_a1245_portal_jet_rank_cleanup import shorten

def factor_key(S):
    U=[]
    for T in S:
        A=tuple(m.ray(F)for F in T);w=Q(1)
        for f,g in zip(T,A):w*=f[g[0][0]]
        U.append((A,w))
    return tuple(sorted(U))
def contacts(S):
    A=co.Counter((h,m.ray(U[h]))for h in range(3)for U in S)
    return sum(k*(k-1)//2 for k in A.values()),len(A)
def nexts(S):
    for h in range(3):
      g,r=(h+1)%3,(h+2)%3
      for i,j in it.permutations(range(len(S)),2):
        A,B=S[i],S[j]
        if m.ray(A[h])!=m.ray(B[h]):continue
        f=A[h][next(k for k,v in m.ray(A[h]))];e=B[h][next(k for k,v in m.ray(B[h]))]
        C={k:v*f for k,v in A[r].items()};D={k:v*e for k,v in B[r].items()}
        opts={Q(-2),Q(-1),Q(-1,2),Q(1,2),Q(1),Q(2)}
        for p,F in enumerate(S):
          if p in (i,j):continue
          for uu,vv,gg,z in [(C,D,r,1),(B[g],A[g],g,-1)]:
            W=coordinate_target([uu,vv],F[gg])
            if W is None or not W.get(0)or not W.get(1):continue
            opts.add(z*W[1]/W[0])
        for t in sorted(opts,key=lambda x:(abs(x.numerator)+x.denominator,x)):
            if abs(t.numerator)>12 or t.denominator>12:continue
            U,V=flip(A,B,h,t)
            if not all(U)or not all(V):continue
            if max(abs(x.numerator)+x.denominator for F in (U,V)for W in F for x in W.values())>40:continue
            yield [U if k==i else V if k==j else W for k,W in enumerate(S)],(h,i,j,str(t))
def score(S):
    c,r=contacts(S)
    n=sum(len(v)for U in S for v in U)
    return (-c,n,r)
def main():
 P=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))['packet_basis']
 S=m.evaluation(m.A['base']);O=[next(j for j,X in enumerate(P)if i in X['I'])for i in range(153)]
 A=json.loads(Path('FMM-A1372-two-plus-exact-first-bridge-seeds-result.json').read_text())
 rr=random.Random(1373);t0=time.monotonic();ext=0;globalbest=4;best=153;total=0
 for seed,F in enumerate(A):
    if time.monotonic()-t0>104:break
    I=F['origin'];U=[[{i:Q(v)for i,v in W}for W in U]for U in F['active']]
    ex=[i for i in range(153)if i not in I];S0=[S[i]for i in ex];L0=[frozenset([O[i]])for i in ex];a0=frozenset(O[i]for i in I)
    A0=[(score(U),U,[])];seen={factor_key(U)};r0=0
    for depth in range(8):
        if time.monotonic()-t0>104:break
        W=[]
        for _,V,P0 in A0:
            total+=1;r0+=1
            L=L0+list([a0]*6);S1=S0+V
            B=action(S1,L,a0,rr)
            if B:
                ext+=1;R,B0,H,T=B;trace=[T]
                for _ in range(12):
                    B=action(R,B0,H,rr)
                    if B is None:break
                    R,B0,H,T=B;trace.append(T)
                if len(H)>globalbest:
                    globalbest=len(H);assert m.brent(R)==36**3
                    m.dump_tape(f'FMM-A1373-exact-local-flip-cascade-{len(H)}.json',R,dict(seed=F['origin'],flips=P0,contacts=trace))
                    print('new capture',len(H),seed,depth,'rank',len(R),flush=True)
                V0=shorten(R)
                if len(V0)<best:
                    best=len(V0);assert m.brent(V0)==36**3
                    m.dump_tape(f'FMM-A1373-exact-rank-{best}.json',V0,dict(seed=F['origin'],flips=P0,contacts=trace))
                    print('new exact rank',best,flush=True)
                    if best<153:raise SystemExit(0)
            for V1,p in nexts(V):
                q=factor_key(V1)
                if q in seen:continue
                seen.add(q); W.append((score(V1),rr.random(),V1,P0+[p]))
        W.sort(key=lambda t:(t[0],t[1]));A0=[(c,V,p)for c,_,V,p in W[:7]]
        if not A0:break
    print(seed,'visited',r0,'generated',len(seen),'contacts',ext,flush=True)
 with Path('FMM-A1373-bridge-local-flip-beam-result.json').open('x')as file:
    json.dump(dict(tested=total,realized_contact=ext,best_cover=globalbest,best_rank=best),file)
if __name__=='__main__':main()
