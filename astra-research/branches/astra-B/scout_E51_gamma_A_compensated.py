"""One exact Gamma_A direction compensated by the full E51 affine row chart."""
from pathlib import Path
from collections import defaultdict,Counter
from fractions import Fraction as F
import sys,time,json
from compile_E35_odd_steiner import build_map,raw_module,rebase,explicit_completion,trace,Tape,System,N
from compile_E51_arithmetic import reverse_gap_formula,multishear,full_portfolio
from E37_odd_deleted_row_fill import tkey
from compile_E51_combined_cuts import transfer
from complete_fmm_crop import rows
from materialize_E51_synthetic_C import exchange_A

def run(d,K,h):
    t0=time.monotonic();n=2*d+1;a=2*d-len(K);P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));_,proj,_,_=multishear(n,K);T=raw_module(n,False);tag=tuple(g for _,V in trace(T,d) for g in V);I={tkey(g):i for i,g in enumerate(tag)}
    build=lambda p,**kw:build_map(n,p,S,Fill,P,Q,True,True,set(),tuned=True,external=True,project=proj,**kw)
    A0,V0=build(0);A1,V1=build(0,row_ghost=True);X=reverse_gap_formula(A0,V0,I,K,d,True);X,sw=exchange_A(A0,A1,V0,V1,I,tag,X,K,d,h,'final','direct')
    A2,V2=build(0,row_ghost=True,free_gamma=True)
    assert A2.n==A1.n+1 and A0.n+len(X)==A1.n
    # True physical C chart from the new synthetic column.
    C0,_=build(2);C1,V1C=build(2,synthetic_column_ghost=True);Y=[C0.zero]*n
    Y[-1]=-C0.atom(2*d*a+h)-C0.atom(2*d*a+d-1)
    cv=transfer(C0,C1,Y);C=tuple(cv(v).x for v in V1C)
    B0,B=build(1)
    F0=rows(A2);nb=A0.n;ga=A2.n-1;H=System();pv,_=full_portfolio(d,K,True,True,True);sw=dict(sw);piv=[I[tkey(sw.get(q,q))]for q in pv]
    for j in piv:
        W=F0(V2[j]);g=W.get(ga,F(0));L={i-nb:v for i,v in W.items()if nb<=i<ga};R={0:-g} if g else {}
        assert H.add(L,R,j)[0]==1
    dr=[W.get(0,F(0)) for W in H.solution(A1.n-nb)]
    av=transfer(A0,A2,[*X,A0.zero]);A=tuple(av(v).x for v in V2);Z=defaultdict(list);live=[];R=tuple(map(rows,(A0,B0,C0)));loss=[]
    for j,qq in enumerate(zip(A,B,C,strict=True)):
        if not (R[1](qq[1]) and R[2](qq[2])):continue
        L=R[0](qq[0]);F1=F0(V2[j]);s=F1.get(ga,F(0))+sum(v*dr[i-nb]for i,v in F1.items()if nb<=i<ga)
        if not s:continue
        live.append(j)
        if L:
            U=tuple((i,-v/s)for i,v in sorted(L.items()));Z[U].append(j)
        else:loss.append(j)
    assert not set(live)&set(piv)
    X0=sorted(Z.items(),key=lambda X:(-len(X[1]),len(X[0]),X[0]));score=len(X0[0][1])-len(loss)if X0 else -len(loss)
    V=[dict(size=len(J),tags=[tag[j]for j in J[:30]],signal=[(i,str(v))for i,v in S0])for S0,J in X0[:8]]
    out=dict(d=d,cutset=K,chosen_C=h,raw_pivots=len(piv),compensated_chart_coordinates=len(dr),nontrivial_direction_coordinates=sum(bool(g)for g in dr),active_terms=len(live),old_extras_lost=len(loss),largest_groups=V,net_exact_before_pair=score,loss_tags=[tag[j]for j in loss],seconds=time.monotonic()-t0,scope='one exact current-chart A Gamma direction while all prescribed E51 A pivot equations are preserved; sparse dictionaries prove grouping, physical artifact required for positive rank savings')
    Path(f'B-E51-COMPENSATED-GAMMA-A-d{d}-k{len(K)}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='largest_groups'else [(r['size'],r['tags'][:3])for r in v]for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),int(sys.argv[3]))
