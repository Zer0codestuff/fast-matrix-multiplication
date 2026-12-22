"""Bounded connected constructive pilot in the minimal inner14 fiber."""
from pathlib import Path
import itertools as it,json,random,time,collections as co
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1471_realize_global_local_two_plus_grafts import first,pack
from fmm_a1371_realize_connected_contact_cascade import plus,flip,action
from fmm_a1410_targeted_two_step_contact_exposure import expose,contacts
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten

def main():
 import sys
 held=int(sys.argv[1]);h=held
 H,S0=read('FMM-A1457-full-r153-core-variant-0.json');F=S0[-14:]
 A0=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L=pivots([{i:Q(v)for i,v in A0['formula'][0][2]}])
 T=[[residue(v,L)if h==g else v for g,v in enumerate(W)]for W in F]
 T=[W for W in T if all(W)];assert len(T)==13
 A=json.loads(Path(f'FMM-A1557-native-D13-h{h}-multiplus-closure-result.json').read_text())
 M={j:[T[i]for i in g]for j,g in enumerate(A['packets'])};D=dict((tuple(i),J)for i,J in A['one']if len(J)>2)
 from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer
 ah,bh=(h+1)%3,(h+2)%3
 E0=[outer(W[ah],W[bh])for W in T]+[outer(T[i][ah],T[j][bh])for g in A['packets']if len(g)==2 and len({m.ray(T[i][h])for i in g})==1 for i,j in it.permutations(g,2)]
 E0=pivots(E0);assert len(E0)==15
 rng=random.Random(286493+17*h);t0=time.monotonic();R=[];Z=co.Counter();seen={factor_key(T)};maxcov=0
 keys=list(D);rng.shuffle(keys)
 for i in keys:
    if time.monotonic()-t0>65:break
    for act,U,info in first(M,i,D[i],rng,t0):
        if time.monotonic()-t0>65:break
        O=[(j,v)for j in sorted(set(M)-act)for v in M[j]]
        S=[*U,*(v for j,v in O)];L0=[*[frozenset(act)]*len(U),*(frozenset({j})for j,v in O)]
        assert len(S)==14 and tensor(S)==tensor(T)
        P=list(it.combinations(range(len(S)),2));rng.shuffle(P)
        for p,q in P:
            if time.monotonic()-t0>65:break
            if (not L0[p]&act) and (not L0[q]&act):continue
            for h in range(3):
                Xf,Yf=S[p][h],S[q][h]
                if m.ray(Xf)==m.ray(Yf):continue
                for j,V in enumerate(S):
                    if j in (p,q)or (L0[p]|L0[q])>=L0[j]:continue
                    a=coordinate_target([Xf,Yf],V[h])
                    if not a or set(a)!={0,1}:continue
                    for a0,b0 in [(Q(1),Q(1)),(Q(-1),Q(1)),(Q(2),Q(1)),(Q(1),Q(-1))]:
                        try:X0,X1,X2=plus(S[p],S[q],h,a[0],-a[1],a0,b0);X0,Y0=flip(X0,V,h,rng.choice([Q(-1),Q(1),Q(2)]))
                        except AssertionError:continue
                        E=L0[p]|L0[q]|L0[j];other=[u for u in range(len(S))if u not in (p,q,j)]
                        Y=[X0,X1,X2,Y0,*[S[u]for u in other]];G=[frozenset(E)]*4+[L0[u]for u in other];B=set(E);path=[]
                        while (z:=action(Y,G,B,rng))is not None:
                            Y,G,B,v=z;path.append(v)
                        if not all(all(C)for C in Y):continue
                        Y=shorten(Y);assert tensor(Y)==tensor(T)
                        f=factor_key(Y)
                        if f in seen:continue
                        seen.add(f);Z[len(B),len(Y)]+=1
                        ext=len(pivots(residue(outer(V[ah],V[bh]),E0)for V in Y))
                        if len(B)>maxcov or len(Y)<=13:
                            rec=dict(width=len(Y),coverage=len(B),outside_bank=ext,first=info,step=[p,q,j,h,str(a0),str(b0)],trace=path)
                            maxcov=max(maxcov,len(B))
                            print(rec,flush=True)
                            if (len(Y)==13 and ext) or len(R)<6:
                                m.dump_tape(f'FMM-A1558-native-D13-h{held}-packet-escape-{len(R)}-r{len(Y)}.json',Y,rec.copy())
                                R.append(rec)
                        if len(R)>=24:break
                    if len(R)>=24:break
                if len(R)>=24:break
            if len(R)>=24:break
        if len(R)>=24:break
    if len(R)>=24:break
 print('hist',dict(Z),len(R),flush=True)
 with Path(f'FMM-A1558-native-D13-h{held}-packet-escape-result.json').open('x')as file:json.dump(dict(hits=R,hist=list(Z.items())),file,indent=2)
if __name__=='__main__':main()
