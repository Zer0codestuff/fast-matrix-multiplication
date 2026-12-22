"""Install the common wire with the two pluses themselves, rather than expose it afterwards."""
from pathlib import Path
import itertools as it,json,collections as co,random,time
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read,contact_parameters,find_parameters,paircols
from fmm_a1471_realize_global_local_two_plus_grafts import pack
from fmm_a1371_realize_connected_contact_cascade import plus,flip,action,attach_group,mul
from fmm_a1410_targeted_two_step_contact_exposure import contacts,expose
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten

def selections(M,I,h,W):
    for i,j in it.permutations(I,2):
        X,Y=M[i],M[j];A=list(pivots(F[h]for F in X).values());B=list(pivots(F[h]for F in Y).values())
        C=coordinate_target(A+B,W)
        if not C:continue
        L={};R={}
        for q,z in C.items():
            if q<len(A):m.add(L,A[q],z)
            else:m.add(R,B[q-len(A)],z)
        if not L or not R:continue
        F0=expose(X,h,L);F1=expose(Y,h,R)
        if F0 is None or F1 is None:continue
        X0,k,t=F0;Y0,l,u=F1
        a=min(L);b=min(R);alpha=L[a]/X0[k][h][a];beta=-R[b]/Y0[l][h][b]
        X,Y=X0[k],Y0[l];Q0=[*(F for n,F in enumerate(X0)if n!=k),*(F for n,F in enumerate(Y0)if n!=l)]
        yield X,Y,Q0,[i,j],alpha,beta,[t,u]

def plus_scales(U,V,a,b,h,T):
    g,r=(h+1)%3,(h+2)%3
    # In the post-plus factors the only new rays before the W flip are
    # B_g - u A_g and A_r/a + u B_r/b, in their literal coordinates.
    R={Q(1),Q(-1),Q(2),Q(1,2)}
    for k,D0,D1 in [(g,V[g],mul(U[g],Q(-1))),(r,mul(U[r],1/a),mul(V[r],1/b))]:
        for F in T:
            V0=F[k];j=min(V0)
            A0=D0.copy();m.add(A0,V0,-A0.get(j,0)/V0[j])
            B0=D1.copy();m.add(B0,V0,-B0.get(j,0)/V0[j])
            if not B0:continue
            R0=-A0.get(min(B0),0)/B0[min(B0)]
            if not R0:continue
            m.add(A0,B0,R0)
            if not A0:R.add(R0)
    return sorted(R)

def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:];F=S[:-21]
 A=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text())
 M={k:[T[i]for i in J]for k,J in enumerate(A['packets'])};A0=pack(M,range(7));B0=pack(M,range(7,14))
 rr=random.Random(1490);tt=time.monotonic();rec=[];cov=0;best=21;C=co.Counter();seen=set()
 for h,x,W in contacts(A0,{0:B0}):
    P=list(selections(M,range(7),h,W));R=list(selections(M,range(7,14),h,W));print('axis',h,'plus seed sides',len(P),len(R),flush=True)
    for (U,V,K,I,a,b,mu),(X,Y,L,J,c,d,nu) in it.product(P,R):
        for u,v in it.product(plus_scales(U,V,a,b,h,T),plus_scales(X,Y,c,d,h,T)):
            if time.monotonic()-tt>125:break
            try:
                F0=plus(U,V,h,a,b,u,1);F1=plus(X,Y,h,c,d,v,1)
            except AssertionError:continue
            K0=set(I)|set(J);N=set(M)-K0
            P0=[F0[0],F1[0],*F0[1:],*F1[1:],*K,*L,*pack(M,N)]
            ts=contact_parameters(P0,h,0,1)
            # Exact rank breakpoints (not small rational values only), plus rational contact values.
            banks=[[paircols(A0,g)for A0 in P0]for g in range(3)]
            R0,_=find_parameters(P0,h,0,1,banks)
            C['candidate']+=len(set(ts)|set(R0))
            for t in sorted(set(ts)|set(R0)|{Q(1),Q(-1)},key=lambda q:(-(q in R0),-len(ts.get(q,())),abs(q.numerator)+q.denominator)):
                if time.monotonic()-tt>125:break
                F2,F3=flip(F0[0],F1[0],h,t)
                O=[F2,F3,*F0[1:],*F1[1:],*K,*L]
                if not all(all(z for z in G)for G in O):continue
                assert tensor(O)==tensor(pack(M,K0))
                S=[*O,*pack(M,N)];L0=[*([frozenset(K0)]*len(O)),*(frozenset([j])for j in sorted(N)for _ in M[j])];ac=set(K0)
                path=[]
                while (q:=action(S,L0,ac,rr))is not None:
                    S,L0,ac,a0=q;path.append(a0)
                if not all(all(z for z in G)for G in S):continue
                f=factor_key(S)
                if f in seen:continue
                seen.add(f);C[len(ac)]+=1
                V0=shorten(S);assert tensor(V0)==tensor(T)
                ctx=dict(axis=h,wire={j:str(v)for j,v in W.items()},packets=sorted(ac),trace=path,
                         parameter=[str(u),str(v),str(t)],sources=[I,J],prep=[mu,nu],local_width=len(V0),
                         singular=R0.get(t,[]),target=sorted(ts.get(t,[])))
                if len(ac)>cov or len(V0)<best:
                    cov=max(cov,len(ac));best=min(best,len(V0))
                    assert m.brent([*F,*V0])==36**3
                    print('gain',cov,'rank',len(F)+len(V0),'ctx',ctx,flush=True)
                    m.dump_tape(f'FMM-A1492-scale-targeted-wire-parameter-c{cov}-r{len(F)+len(V0)}-{len(rec)}.json',[*F,*V0],ctx.copy())
                    rec.append(ctx)
                if best<21:break
            if best<21:break
        if best<21 or time.monotonic()-tt>125:break
    if best<21 or time.monotonic()-tt>125:break
 print('hist',dict(C),'best',best,'coverage',cov,flush=True)
 with Path('FMM-A1492-scale-targeted-wire-parameters-result.json').open('x')as file:json.dump(dict(hits=rec,counts=C,best=best,coverage=cov),file,indent=2)
if __name__=='__main__':main()
