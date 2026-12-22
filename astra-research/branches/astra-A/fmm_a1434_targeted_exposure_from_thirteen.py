"""Directed exact exposures for new physical contacts beyond the nine-packet cascade."""
from pathlib import Path
import itertools as it,json,collections as co,gzip,time,random
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1371_realize_connected_contact_cascade import flip,attach_group,action,mul
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1245_portal_jet_rank_cleanup import shorten,tensor as expand

def direct(S,h,W):
    q=m.ray(W);groups={}
    for i,F in enumerate(S):
        if m.ray(F[h])==q:return S,i
        for g in range(3):
            if g!=h:groups.setdefault((g,m.ray(F[g])),[]).append(i)
    for (g,w),I in groups.items():
        if len(I)<2:continue
        d=coordinate_target([S[i][h]for i in I],W)
        if d is None:continue
        try:V=attach_group(S,I,g,h,dict(q))
        except AssertionError:continue
        B=[S[i]for i in range(len(S))if i not in I];return [*B,*V],len(B)
    return None

def preparatory(S,h,W):
    Q0=[tuple(m.ray(A[i])for i in range(3))for A in S]
    for g in range(3):
      r,s=(g+1)%3,(g+2)%3
      for i,j in it.permutations(range(len(S)),2):
        A,B=S[i],S[j]
        if Q0[i][g]!=Q0[j][g]:continue
        f=A[g][Q0[i][g][0][0]];e=B[g][Q0[j][g][0][0]]
        C=mul(A[s],f);D=mul(B[s],e)
        opts=set()
        for X,Y,k,sign,p in [(C,D,s,1,i),(B[r],A[r],r,-1,j)]:
            if k==h:
                for q,F in enumerate(S):
                    if q in (i,j):continue
                    if not any(Q0[p][t]==Q0[q][t]for t in range(3)if t!=h):continue
                    u=coordinate_target([X,Y,F[h]],W)
                    if u is not None and u.get(0)and u.get(1):
                        opts.add(sign*u[1]/u[0])
                u=coordinate_target([X,Y],W)
                if u is not None and u.get(0)and u.get(1):opts.add(sign*u[1]/u[0])
            else:
                for q,F in enumerate(S):
                    if q in (i,j):continue
                    u=coordinate_target([X,Y],F[k])
                    if u is not None and u.get(0)and u.get(1):opts.add(sign*u[1]/u[0])
        opts.update([Q(1),Q(-1)])
        for t in sorted(opts,key=lambda x:(abs(x.numerator)+x.denominator,x)):
            if abs(t.numerator)>50 or t.denominator>50:continue
            u,v=flip(A,B,g,t)
            if all(u)and all(v):
                yield [u if k==i else v if k==j else X for k,X in enumerate(S)],(g,i,j,str(t))
def expose(S,h,W,depth=1):
    B=direct(S,h,W)
    if B is not None:return (*B,[])
    if not depth:return
    seen={factor_key(S)};t=0
    for A,x in preparatory(S,h,W):
        k=factor_key(A)
        if k not in seen:
            seen.add(k);t+=1
            R=direct(A,h,W)
            if R is not None:return (*R,[x])
        if t>=180:break

def contacts(S,T):
    R=[]
    for h in range(3):
        A=[U[h]for U in S];Ai=[U for U in __import__('fmm_a1277_exact_pole_lines_rankdrop_and_contact',fromlist=['pivots']).pivots(A).values()]
        for i,F in T.items():
            B=[U[h]for U in F]; Bi=[U for U in __import__('fmm_a1277_exact_pole_lines_rankdrop_and_contact',fromlist=['pivots']).pivots(B).values()]
            _,d0=dependencies([*Ai,*Bi],m.P)
            if not d0:continue
            _,D=dependencies([*Ai,*Bi])
            for W in D:
                u={}
                for j,v in W.items():
                    if j<len(Ai):m.add(u,Ai[j],v)
                if u:R.append((h,i,dict(m.ray(u))))
    return R
def main():
 P=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))['packet_basis']
 S=m.evaluation(m.A['base']);O=[next(j for j,X in enumerate(P)if i in X['I'])for i in range(153)]
 H=json.loads(Path('FMM-A1422-exact-physical-coverage-13.json').read_text())
 I=set().union(*(set(row[1])for row in H['path']));J={i for j in I for i in P[j]['I']}
 G=[[{i:Q(v)for i,v in W}for W in U]for U in H['formula']]
 D=co.Counter(factor_key([S[i]for i in range(len(S))if i not in J]));U=[]
 for A in G:
    K=factor_key([A])[0]
    if D[K]>0:D[K]-=1
    else:U.append(A)
 T={i:[S[k]for k in G0['I']]for i,G0 in enumerate(P)if i not in I}
 t0=time.monotonic();rr=random.Random(1410);path=[];fail=[]
 for rnd in range(16):
    if time.monotonic()-t0>110:break
    C=sorted(contacts(U,T),key=lambda q:(len(T[q[1]]),len(q[2]),q[0],q[1]))
    print('round',rnd,'captured',len(I),'candidates',len(C),flush=True)
    for h,j,W in C:
        if time.monotonic()-t0>110:break
        R=expose(T[j],h,W)
        if R is None:
            fail.append([h,j,'outside']);continue
        P0=expose(U,h,W)
        if P0 is None:
            fail.append([h,j,'inside']);continue
        A,i,t=P0;B,k,v=R
        A[i],B[k]=flip(A[i],B[k],h,rr.choice([Q(1),Q(-1)]))
        X=U+T[j];U=A+B;assert expand(X)==expand(U)
        I.add(j);T.pop(j);path.append(dict(target=j,h=h,inside=t,outside=v));break
    else:
        break
    if len(I)==13+rnd:break
    S1=shorten([*U,*(z for B in T.values()for z in B)])
    assert m.brent(S1)==36**3
    print('verified',len(I),'products after shortening',len(S1),flush=True)
    m.dump_tape(f'FMM-A1434-targeted-contact-coverage-{len(I)}.json',S1,dict(path=path,packets=sorted(I)))
    if len(S1)<153:break
 with Path('FMM-A1434-targeted-contact-exposure-result.json').open('x')as file:json.dump(dict(noticed=fail,path=path,packets=sorted(I)),file)
if __name__=='__main__':main()
