"""Bounded constructive search across alternative two-plus singleton circuits."""
from pathlib import Path
import itertools as it,json,collections as co,gzip,time,random
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1371_realize_connected_contact_cascade import plus,flip,action
from fmm_a1245_portal_jet_rank_cleanup import shorten
from fmm_a1370_smallest_exact_global_two_plus_envelope import main as unused

def main():
 P=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))['packet_basis']
 S=m.evaluation(m.A['base']);O=[next(j for j,X in enumerate(P)if i in X['I'])for i in range(153)]
 A=json.loads(Path('FMM-A1367-packet-circuits-through-four-result.json').read_text())['quads_union']
 Q0=[(I,H)for I,H in A if all(len(P[i]['I'])==1 for i in I)]
 rr=random.Random(1422);rr.shuffle(Q0);t0=time.monotonic();best=153;bestn=9;tested=0;hist=co.Counter();saved=[]
 for I,hs in Q0:
    if time.monotonic()-t0>108:break
    J=[P[i]['I'][0]for i in I];K=[i for i in range(153)if i not in J]
    ls0=[frozenset([O[i]])for i in K];st0=[S[i]for i in K]
    A0=frozenset(I)
    for h in hs:
        _,ks=dependencies([S[i][h]for i in J])
        for e in ks:
            if len(e)!=4:continue
            for b in range(1,4):
                if time.monotonic()-t0>108:break
                z0=[0,b];z1=[i for i in range(1,4)if i!=b]
                gg=rr.choice([Q(1),Q(-1),Q(2),Q(1,2)])
                u=plus(S[J[z0[0]]],S[J[z0[1]]],h,e[z0[0]],-e[z0[1]],gg,1)
                v=plus(S[J[z1[0]]],S[J[z1[1]]],h,-e[z1[0]],e[z1[1]],1,gg)
                u0,v0=flip(u[0],v[0],h,gg)
                st=[*st0,u0,*u[1:],v0,*v[1:]]
                ls=[*ls0,*([A0]*6)];ac=A0;path=[]
                for k in range(24):
                    V=action(st,ls,ac,rr)
                    if V is None:break
                    st,ls,ac,z=V;path.append(z)
                tested+=1;hist[len(ac)]+=1
                if len(ac)>=bestn:
                    assert m.brent(st)==36**3
                    a=len(ac)
                    if a>bestn:
                        bestn=a;print('NEW COVER',a,'rank',len(st),'seed',J,'tested',tested,flush=True)
                        m.dump_tape(f'FMM-A1422-exact-physical-coverage-{a}.json',st,dict(origin=J,path=path,packets=sorted(ac)))
                        saved.append([a,len(st),J])
                    Y=shorten(st)
                    if len(Y)<best:
                        assert m.brent(Y)==36**3
                        best=len(Y);print('NEW RANK',best,flush=True)
                        m.dump_tape(f'FMM-A1422-exact-physical-rank-{best}.json',Y,dict(origin=J,path=path,packets=sorted(ac)))
                if tested%30==0:print('at',tested,'hist',dict(hist),'best',bestn,flush=True)
                if best<153:break
            if best<153:break
        if best<153:break
    if best<153:break
 with Path('FMM-A1422-singleton-circuit-guided-physical-flips-result.json').open('x')as file:
    json.dump(dict(tested=tested,hist=hist,best_rank=best,best_coverage=bestn,saved=saved),file)
if __name__=='__main__':main()
