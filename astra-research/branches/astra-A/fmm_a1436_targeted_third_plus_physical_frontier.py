"""Use one explicit third plus to install a missing physical bridge, then exact rank cleanup."""
from pathlib import Path
import itertools as it,json,collections as co,gzip,time,random
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1371_realize_connected_contact_cascade import plus,flip,action
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1410_targeted_two_step_contact_exposure import expose,contacts
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1245_portal_jet_rank_cleanup import shorten,tensor as expand

def materialize(k,S,P):
    H=json.loads(Path(f'FMM-A1422-exact-physical-coverage-{k}.json').read_text())
    I=set().union(*(set(row[1])for row in H['path']));J={i for j in I for i in P[j]['I']}
    G=[[{i:Q(v)for i,v in W}for W in U]for U in H['formula']]
    D=co.Counter(factor_key([S[i]for i in range(len(S))if i not in J]));U=[]
    for A in G:
        K=factor_key([A])[0]
        if D[K]>0:D[K]-=1
        else:U.append(A)
    assert not any(D.values())
    T={i:[S[k]for k in G0['I']]for i,G0 in enumerate(P)if i not in I}
    return I,U,T,H

def main():
 P=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))['packet_basis']
 S=m.evaluation(m.A['base']);O=[next(j for j,X in enumerate(P)if i in X['I'])for i in range(153)]
 t0=time.monotonic();rr=random.Random(1436);best=153;bestn=13;C=co.Counter();found=[]
 for n in (13,12,11,10):
    I,U,T,H=materialize(n,S,P)
    nb=len(U);hit=0
    for h,j,W in contacts(U,T):
        if time.monotonic()-t0>125:break
        O0=expose(T[j],h,W)
        if O0 is None:C['outside']+=1;continue
        X,k,v=O0
        for a,b in it.permutations(range(nb),2):
            q=coordinate_target([U[a][h],U[b][h]],W)
            if q is None or not q.get(0)or not q.get(1):continue
            if time.monotonic()-t0>125:break
            hit+=1
            for scale in [Q(1),Q(-1),Q(2)]:
                L=plus(U[a],U[b],h,q[0],-q[1],scale,1)
                A,B=flip(L[0],X[k],h,rr.choice([Q(1),Q(-1)]))
                V=[*(U[i]for i in range(nb)if i not in (a,b)),A,*L[1:],*(B if i==k else W0 for i,W0 in enumerate(X))]
                assert expand(V)==expand(U+T[j])
                TT=[(p, z)for p in T if p!=j for z in T[p]]
                new=frozenset(I|{j})
                st=[*V,*(z for p,z in TT)];ls=[*([new]*len(V)),*(frozenset([p])for p,z in TT)]
                ac=set(new);path=[]
                for l in range(18):
                    R=action(st,ls,ac,rr)
                    if R is None:break
                    st,ls,ac,d=R;path.append(d)
                C[len(ac)]+=1
                if len(ac)>=bestn:
                    assert m.brent(st)==36**3
                    if len(ac)>bestn:
                        bestn=len(ac);print('new coverage',bestn,'from',n,'target',j,'rank',len(st),flush=True)
                        m.dump_tape(f'FMM-A1436-targeted-third-plus-coverage-{bestn}.json',st,dict(original=H['origin'],origin_packets=sorted(I),initial_full_tape=n,
                           third=dict(axis=h,terms=[a,b],packet=j,coef=[str(q[0]),str(-q[1])]),packets=sorted(ac),path=path))
                    R=shorten(st);assert m.brent(R)==36**3
                    if len(R)<best:
                        best=len(R);print('new exact rank',best,flush=True)
                        m.dump_tape(f'FMM-A1436-targeted-third-plus-rank-{best}.json',R,dict(origin=H['origin'],path=path))
                        if best<153:raise SystemExit(0)
    print(n,'available targeted successful pairs',hit,'hist',dict(C),flush=True)
 with Path('FMM-A1436-targeted-third-plus-physical-frontier-result.json').open('x')as file:json.dump(dict(tests=dict(C),best_rank=best,best_coverage=bestn),file)
if __name__=='__main__':main()
