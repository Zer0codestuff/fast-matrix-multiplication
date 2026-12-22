"""Expose L directly by an inner plus and test exact physical cleanup against the seven-term tail."""
from pathlib import Path
import itertools as it,json,random,time,collections as co
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read,paircols,find_parameters,contact_parameters
from fmm_a1371_realize_connected_contact_cascade import plus,flip
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten

def main():
 H,S0=read('FMM-A1538-inner-sequential-v2-3-r153.json');T=S0[-21:];F=S0[:-21]
 L=m.ray(T[0][2]);W=dict(L);B=tensor(T);rng=random.Random(441425);time0=time.monotonic()
 seen={factor_key(T)};D=co.Counter();saved=[]
 for h in range(3):
    K=[i for i in range(7)if m.ray(T[i][h])==L]
    for i,j in it.permutations(range(7,21),2):
        if time.monotonic()-time0>70:break
        if m.ray(T[i][h])==m.ray(T[j][h]):continue
        G=coordinate_target([T[i][h],T[j][h]],W)
        if G is None or set(G)!={0,1}:continue
        D['source']+=1
        for k,r,s in it.product(K,(Q(1),Q(-1),Q(2),Q(1,2)),(Q(1),Q(-1),Q(2))):
            if time.monotonic()-time0>70:break
            try:A0,A1,A2=plus(T[i],T[j],h,G[0],-G[1],r,s)
            except AssertionError:continue
            R=[A0,T[k],A1,A2,*[v for u,v in enumerate(T)if u not in (i,j,k)]];assert len(R)==22
            P=[[paircols(v,a)for v in R]for a in range(3)]
            Q0,dx=find_parameters(R,h,0,1,P);Q1=contact_parameters(R,h,0,1)
            ts=sorted(set(Q0)|set(Q1)|{Q(1),Q(-1)})
            for t in ts:
                X,Y=flip(R[0],R[1],h,t)
                S=shorten([X,Y,*R[2:]])
                if not all(all(A)for A in S):continue
                sig=factor_key(S)
                if sig in seen:continue
                seen.add(sig);assert tensor(S)==B;D[f'width{len(S)}']+=1
                if len(S)<=21:
                    assert m.brent([*F,*S])==36**3
                    rec=dict(h=h,i=i,j=j,k=k,coefs=[str(r),str(s),str(t)],size=len(S),rank_drop=Q0.get(t,[]),contact=sorted(Q1.get(t,())))
                    if len(saved)<32:
                        m.dump_tape(f'FMM-A1549-isolated-physical-bridge-{len(saved)}-r{len(F)+len(S)}.json',[*F,*S],rec.copy())
                        saved.append(rec);print(rec,flush=True)
                if len(S)<21:break
            else:continue
            break
         # maintain finite time bound; wider search is a separate checkpoint
 print('counts',dict(D),flush=True)
 with Path('FMM-A1549-isolated-physical-bridge-result.json').open('x')as file:json.dump(dict(hits=saved,counts=D),file,indent=2)
if __name__=='__main__':main()
