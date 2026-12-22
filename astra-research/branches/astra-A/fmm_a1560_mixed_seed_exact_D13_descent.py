"""Finite exact flip breakpoints after quotienting the isolated C14 seed along L."""
from pathlib import Path
import itertools as it,json,time,collections as co
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read,paircols,find_parameters,contact_parameters
from fmm_a1371_realize_connected_contact_cascade import flip
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1373_bridge_local_flip_beam import factor_key
from fmm_a1245_portal_jet_rank_cleanup import tensor,shorten
from fmm_a1464_completion_packet_barrier_and_jacobian import packets
from fmm_a1238_portal_parallel_exact_rebase import dependencies

def main():
 H,S0=read('FMM-A1538-inner-sequential-v2-3-r153.json');R=S0[-14:]
 A=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L=pivots([{i:Q(v)for i,v in A['formula'][0][2]}])
 _,T0=read('FMM-A1457-full-r153-core-variant-0.json');T0=T0[-14:];G,_=packets(T0)
 OUT=[];clock=time.monotonic()
 for h in (0,):
    R0=[[residue(v,L)if h==g else v for g,v in enumerate(F)]for F in R]
    target=tensor(R0);assert len(R0)==14 and all(all(v)for v in R0)
    missing=[11,9,10][h]
    a,b=(h+1)%3,(h+2)%3
    from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer
    E=[outer(F[a],F[b])for j,F in enumerate(T0)if j!=missing]
    E.extend(outer(T0[i][a],T0[j][b])for Z in G if len(Z)==2 and len({m.ray(T0[i][h])for i in Z})==1 for i,j in it.permutations(Z,2));E0=pivots(E);assert len(E0)==15
    from glob import glob
    SS=[(R0,[['isolated projection']])]
    for f in sorted(glob(f'FMM-A1558-native-D13-h{h}-packet-escape-*-r14.json')):
        meta,Sa=read(f);assert tensor(Sa)==target
        SS.append((Sa,[[f]]))
    seen={factor_key(v)for v,p in SS};stack=SS;report=[];count=co.Counter()
    for depth in range(6):
        N=[]
        for S,trace in stack:
            if time.monotonic()-clock>60:break
            bank=[[paircols(F,g)for F in S]for g in range(3)]
            for g in range(3):
                G0=co.defaultdict(list)
                for i,F in enumerate(S):G0[m.ray(F[g])].append(i)
                for z in G0.values():
                    for i,j in it.permutations(z,2):
                        Q0,D=find_parameters(S,g,i,j,bank);Q1=contact_parameters(S,g,i,j)
                        count['pencils']+=1
                        for t in (set(Q0)|set(Q1)|{Q(1),Q(-1)}):
                            X,Y=flip(S[i],S[j],g,t)
                            if not all(X)or not all(Y):continue
                            S1=[X if k==i else Y if k==j else F for k,F in enumerate(S)]
                            S1=shorten(S1);assert tensor(S1)==target
                            v=factor_key(S1)
                            if v in seen:continue
                            seen.add(v);count[f'new_{len(S1)}']+=1
                            p=[*trace,[g,i,j,str(t),Q0.get(t,[]),sorted(Q1.get(t,()))]]
                            if len(S1)==13:
                                ext=len(pivots(residue(paircols(F,h),E0)for F in S1))
                                rec=dict(h=h,n=len(S1),outside_native_envelope_dim=ext,trace=p)
                                if len(report)<30:
                                    fo=f'FMM-A1560-mixed-seed-projected-h{h}-{len(report)}-r13.json'
                                    rec['file']=fo;m.dump_tape(fo,S1,rec.copy());print(rec,flush=True)
                                report.append(rec)
                                if ext:break
                            score=(h==g,-len(Q1.get(t,())),abs(t.numerator)+t.denominator)
                            N.append((score,S1,p))
                        if any(z['outside_native_envelope_dim']for z in report):break
                    if any(z['outside_native_envelope_dim']for z in report):break
                if any(z['outside_native_envelope_dim']for z in report):break
            if any(z['outside_native_envelope_dim']for z in report):break
        print(h,depth,count,flush=True)
        if not N or time.monotonic()-clock>60 or any(z['outside_native_envelope_dim']for z in report):break
        N.sort(key=lambda t:t[0]);stack=[(v,p)for z,v,p in N[:42]if len(v)==14]
    OUT.append(dict(h=h,hits=report,count=dict(count)))
 with Path('FMM-A1560-mixed-seed-projected-D13-descent-result.json').open('x')as file:json.dump(OUT,file,indent=2)
if __name__=='__main__':main()
