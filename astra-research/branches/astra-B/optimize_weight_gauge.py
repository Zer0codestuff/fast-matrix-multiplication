"""Choose the cheapest output phase and exactly distribute rational gauges."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json,random,sys,gc
from e12_circuit import circuit,Tape,N
from e20_lane_adjoint import synth
from fast_exact_trace_merge import merge


def weighted_direct(T,out,weights):
    # Reuse the same underlying gates; Tape interns cached weighted aliases.
    O=[(N(T,i)*q).x for i,q in zip(out,weights,strict=True)]
    return O,sum(T.live(O)[1].values())

def run(d,variant,styles=('one','small'),rich=False,prepared=None):
    s,T,O,W,sy,fr=circuit(d,variant=variant) if prepared is None else prepared
    r=len(W)
    U,V,ratios,counts=zip(*(merge(t,o,False) for t,o in zip(T,O)))
    direct=[sum(t.live(o)[1].values()) for t,o in zip(U,V)]
    plan={};best=None
    for p in range(3):
        q0=(p+1)%3;q1=(p+2)%3
        orient=[s[q0],s[q1],s[p]];area=orient[0]*orient[2]
        arrangements=[(0,0)]
        if rich:arrangements.extend((a,b) for a,b in product(range(4),repeat=2) if a or b)
        stages={}
        # Bit 1 retains the phase's merge ratio in that direct map; bit 2
        # installs the original tensor coefficient there instead of in output.
        for a,b in arrangements:
            if a&2 and b&2:continue
            base0=ratios[q0] if a&1 else [F(1)]*r;base1=ratios[q1] if b&1 else [F(1)]*r
            if (q0,a) not in stages:
                arr=[x*w for x,w in zip(base0,W)] if a&2 else base0
                stages[q0,a]=(V[q0],direct[q0]) if not a else weighted_direct(U[q0],V[q0],arr)
            if (q1,b) not in stages:
                arr=[x*w for x,w in zip(base1,W)] if b&2 else base1
                stages[q1,b]=(V[q1],direct[q1]) if not b else weighted_direct(U[q1],V[q1],arr)
            Co,j0=stages[q0,a];Do,j1=stages[q1,b]
            X=ratios[p]
            if not (a&1):X=[x*y for x,y in zip(X,ratios[q0])]
            if not (b&1):X=[x*y for x,y in zip(X,ratios[q1])]
            if not ((a|b)&2):X=[w*x for w,x in zip(W,X)]
            for mode in styles:
                A,oo=synth(U[p],V[p],X,mode)
                addscale=A.live(oo)[1];j2=sum(addscale.values())
                S=j0+j1+j2+area;tag=f'{p}-{a}{b}-{mode}'
                plan[tag]=dict(norm=S,linear=S-area,shape=orient,phases=[j0,j1,j2],adjoint=dict(addscale),source_linear=[j0,j1])
                if best is None or S<best[0]:
                    best=(S,tag,A,oo,U[q0],Co,U[q1],Do)
                    print(d,variant,tag,plan[tag],flush=True)
                del A,oo
        gc.collect()
    S,tag,A,oo,X,XX,Y,YY=best;q=plan[tag];a,b,c=q['shape']
    rng=random.Random(631931)
    for it in range(3):
        x=[F(rng.randrange(-7,8),rng.randrange(1,8)) for _ in range(X.n)];y=[F(rng.randrange(-7,8),rng.randrange(1,8)) for _ in range(Y.n)]
        P=A.evaluate([u*v for u,v in zip(X.evaluate(x,XX),Y.evaluate(y,YY),strict=True)],oo)
        R=[sum(x[i*b+j]*y[j*c+k] for j in range(b)) for k in range(c) for i in range(a)]
        assert P==R
    D=dict(d=d,variant=variant,best=tag,products=r,linear=q['linear'],shape=q['shape'],source_linear=q['source_linear'],
           mode_info=plan,dense_output_checks=3*a*c)
    Path(f'WEIGHT-GAUGE-d{d}-{variant}.json').write_text(json.dumps(D,indent=2)+'\n')
    print({k:v for k,v in D.items() if k!='mode_info'},flush=True)

if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2] if len(sys.argv)>2 else 'e12-c17',('one','small','max') if '--styles' in sys.argv else ('one','small'),'--rich' in sys.argv)
