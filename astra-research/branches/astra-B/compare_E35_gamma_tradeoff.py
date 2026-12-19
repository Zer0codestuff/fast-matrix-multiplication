"""Independent gamma gauges: exact finite rank/arithmetic Pareto archive."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json,sys,time
from random import Random
from compile_E35_odd_steiner import build_map, raw_module, rebase, explicit_completion, drops,trace,live,HERE
from optimize_E35_odd_adjoint import gauge
from e20_lane_adjoint import synth

def run(n,mask):
    start=time.monotonic();d=n//2;t=d-2;P,Q=rebase(n);Fill,S=explicit_completion(n,mask);M=raw_module(n,False)
    off=drops(d,mask,True,True);base=[t for f,tags in trace(M,d) for t in tags if t not in off]
    L0=tuple(int(x) for x in sys.argv[3]) if len(sys.argv)>3 else tuple(range(8));out=[]
    for bits in L0:
        G={j for j in range(3) if (bits>>j)&1};dead=set(off)
        dead.update(('edge',(2,3),v+(u-j)%3) for j in set(range(3))-G for u,v in ((1,3),(2,9)))
        tags=[T for T in base if T not in dead];r=len(tags);assert r==len(base)-6+2*len(G)
        mark=[a in ('tri','cube') and d in q for a,q,k in tags];R=[]
        stage=[]
        for p in (0,1,2):
            c,o=build_map(n,p,S,Fill,P,Q,True,True,dead,tuned=True,external=True,gamma_zero=p in G)
            assert len(o)==r
            R.append((c,o));stage.append({})
            for gu in (False,True):
                O,W=gauge(c,o,gu);stage[-1][gu]=(O,W,sum(live(c,O)[1].values()))
        best=None;men=[]
        for gi in ((False,False,False),(True,True,False),(True,True,True)):
            (u,v,w)=tuple(stage[i][a] for i,a in enumerate(gi));D=u[2]+v[2];W=[a*b*c*(-t if q else 1) for a,b,c,q in zip(u[1],v[1],w[1],mark,strict=True)]
            A,B=synth(R[2][0],w[0],W,'target');count=dict(live(A,B)[1]);ell=D+sum(count.values());men.append(dict(gauges=gi,linears=ell))
            if best is None or ell<best[0]:best=(ell,gi,A,B,count,D)
        ell,gi,A,B,count,D=best;RNG=Random(519700+bits);a,b,c=S;checks=0
        for trial in range(2):
            q=[F(RNG.randint(-3,4),RNG.randint(1,4)) for i in range(a*b)];w=[F(RNG.randint(-2,3),RNG.randint(1,3)) for i in range(b*c)]
            z=[x*y for x,y in zip(R[0][0].evaluate(q,stage[0][gi[0]][0]),R[1][0].evaluate(w,stage[1][gi[1]][0]),strict=True)]
            y=A.evaluate(z,B);assert y==[sum(q[i*b+j]*w[j*c+k] for j in range(b)) for k in range(c) for i in range(a)],bits;checks+=len(y)
        D0,D1=(stage[p][gi[p]][2] for p in (0,1));eff=(D0,D1,ell+a*c-r-D0-D1);assert min(eff)>=0
        row=dict(zero_phases=sorted(G),binary_mask=bits,shape=S,rank=r,linear=ell,exact_output_checks=checks,compile_choices=men,effective_direct=eff)
        out.append(row);print(row,'sec',round(time.monotonic()-start,1),flush=True)
        PARETO=[q for q in out if not any((t['rank']<=q['rank'] and t['linear']<=q['linear'] and (t['rank'],t['linear'])!=(q['rank'],q['linear'])) for t in out)]
        (HERE/f'E35-ODD-GAMMA-PARETO-n{n}-mask{"".join(map(str,mask))}.json').write_text(json.dumps(dict(n=n,axes=mask,scope='Independent legal gamma shifts; zeroing each phase increases its displayed rank by 2 but can save linear gates; exact Q projection.',cases=out,pareto=PARETO),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2])))
