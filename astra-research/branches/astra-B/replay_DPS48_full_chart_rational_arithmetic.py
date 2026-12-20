"""Exact Q DPS ambient curve witnesses and matched arithmetic probes."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import gzip,sys,json,time,subprocess
from scout_DPS48_F37_curve_arithmetic import base,ref,ev,emit,candidate_events,primitive
from slp_tools import calc,transpose,tensor_ok,fmt
from install_E51_column_aggregate import normalize,write
from E35_odd_triangle_star_potential_materialize import verify
from reconstruct_DPS48_full_tangent import get_data,froze

def term(U):
    P=[primitive(v)for v in U];w=P[0][1]*P[1][1]*P[2][1];return tuple(j for j,k in P),w
def run(name,deg):
    P=Path(f'DPS48-FULL-CHART-RATIONAL-{name}-order{deg}.json');A=json.loads(P.read_bytes());T,D=get_data(name);fr=froze(T)
    L=[term(V)for V in zip(*ref,strict=True)];H0=Counter(L);U=[];tm=time.monotonic()
    for J in A:
        if 'rational_curve' not in J:continue
        axis=J['axis'];V=[(tuple(map(F,a)),tuple(map(F,b)))for a,b in J['rational_curve']]
        W=[[[([x/D for x in a],b)for a,b in V[(i*48+r)*16:(i*48+r+1)*16]]for i in range(3)]for r in range(48)]
        def val(s):
            try:R=[[[ev(a,s)/ev(b,s)for a,b in B]for B in A]for A in W]
            except ZeroDivisionError:return
            if not all(all(any(v)for v in U)for U in R):return
            return R
        events=candidate_events(W)
        for t in (F(0),F(1),F(-1),F(1,2),F(-1,2),F(2),F(-2),F(1,3),F(-1,3)):events[t]+=1
        R=[];memo=set();seen=0;physical=None
        for t,ct in sorted(events.items(),key=lambda z:(-z[1],max(abs(z[0].numerator),z[0].denominator)))[:25]:
            V=val(t)
            if V is None:continue
            Q=tuple(term(A)for A in V)
            if Q in memo:continue
            memo.add(Q)
            if Counter(Q)==H0 and t!=0:continue
            ar=tuple([tuple(U[j])for U in V]for j in range(3))
            tests=[emit(S,A)for S,A in zip(base,ar,strict=True)]
            cost=sum(v for S,v in tests)+32
            assert tensor_ok(calc(tests[0][0])[1],calc(tests[1][0])[1],calc(transpose(tests[2][0]))[1])==[0,0,0]
            cnt=sum(Q[i]!=L[i]for i in fr)
            rec=dict(t=str(t),arithmetic=cost,score=ct,changes=sum(q!=w for q,w in zip(Q,L,strict=True)),frozen_term_changes=cnt,slot_costs=[v for S,v in tests],full_check=4096)
            R.append(rec);print(axis,rec,flush=True)
            if cnt and physical is None:
                rows=[]
                for A in V:
                    # FMMQ trace stores C transposed relative to physical output.
                    U=[A[0],A[1],[A[2][4*(i%4)+i//4]for i in range(16)]]
                    Q0=[normalize(dict((i,x)for i,x in enumerate(v)if x))for v in U];wt=Q0[0][0]*Q0[1][0]*Q0[2][0]
                    rows.append((wt,tuple(tuple(Y)for q,Y in Q0)))
                pp=f'4x4x4_m48_Q_B-DPS201-FULL-CHART-RATIONAL-axis{axis}'
                physical=verify((4,4,4),rows,pp,[set(),set(),set()])
                rec['archived']=physical
            if cost<201:
                Q0=[S for S,v in tests]
                for n,S in zip(('L','R','Pt','P'),(*Q0,transpose(Q0[2])),strict=True):Path(f'DPS48-B-RATIONAL-CURVE-axis{axis}-{n}.slp').write_text(fmt(S))
        U.append(dict(axis=axis,events=len(events),cases=R,physical=physical));Path(f'DPS48-FULL-CHART-RATIONAL-ARITHMETIC-{name}-order{deg}.json').write_text(json.dumps(U,indent=2)+'\n')
        print('axis done',axis,len(R),time.monotonic()-tm,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
