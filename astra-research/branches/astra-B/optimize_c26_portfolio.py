"""Exact add/scale improvements after the uniform C26/C27 compiler."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json,sys,random
from c26_circuit import compile
from e12_circuit import weighted_adjoint
from e20_lane_adjoint import synth
from fast_exact_trace_merge import merge

def run(d=14,variant='c26'):
    if variant in ('e12','e12-c17','e20'):
        from e12_circuit import circuit
        dims,T,out,W,syn,front=circuit(d,variant=variant)
    else:dims,T,out,W,syn,front=compile(d,variant)
    menus=[]
    for p,(x,p0) in enumerate(zip(T,out)):
        menu=[(x,p0,[F(1)]*len(W),{})]
        for style in (True,False):
            if style and d>35:menu.append(None);continue
            y,q,w,stats=merge(x,p0,style)
            menu.append((y,q,w,stats))
        menus.append(menu)
    if "--short" in sys.argv:patterns=((0,0,0),(2,2,2),(2,2,1)) if d<=35 else ((0,0,0),(2,2,2))
    summary={}
    patterns=product(range(3),repeat=3) if d<=20 else ((0,0,0),(1,1,1),(2,2,1),(2,2,2)) if d<=35 else ((0,0,0),(2,2,2))
    for pattern in patterns:
        choice=[menus[p][i] for p,i in enumerate(pattern)]
        L=sum(sum(x.live(q)[1].values()) for x,q,ratio,stats in choice[:2])
        W0=[a*b*c*w for a,b,c,w in zip(*(q[2] for q in choice),W,strict=True)]
        x,q,_,_=choice[2]
        X,Y=synth(x,q,W0,'one');_,u=X.live(Y)
        score=L+sum(u.values());p0=''.join(map(str,pattern))
        if not any(pattern):
            A,R,_=weighted_adjoint(T[2],out[2],W,syn,front,F(d-2));_,v=A.live(R)
            original=L+sum(v.values())
        summary[p0]=dict(linear=score,adjoint=dict(u),source_linear=[sum(t.live(o)[1].values()) for t,o,ratio,_ in choice[:2]])
        print(d,variant,p0,score,flush=True)
    label=min(summary,key=lambda q:summary[q]['linear'])
    if summary[label]['linear']>=original:label='uniform'
    if label=='uniform':Y,O=T[:2],out[:2];X,OO,_=weighted_adjoint(T[2],out[2],W,syn,front,F(d-2))
    else:
        Z=[menus[p][int(i)] for p,i in enumerate(label)];Y=[r[0] for r in Z[:2]];O=[r[1] for r in Z[:2]]
        W0=[a*b*c*w for a,b,c,w in zip(*(q[2] for q in Z),W,strict=True)]
        X,OO=synth(Z[2][0],Z[2][1],W0,'one')
    rng=random.Random(31184);a,b,c=dims
    for _ in range(3):
        Q=[[F(rng.randint(-6,7),rng.randint(1,8)) for _ in range(t.n)] for t in Y]
        L,R=[t.evaluate(y,o) for t,y,o in zip(Y,Q,O)]
        V=X.evaluate([a*b for a,b in zip(L,R,strict=True)],OO)
        ref=[sum(Q[0][i*b+j]*Q[1][j*c+k] for j in range(b)) for k in range(c) for i in range(a)]
        assert V==ref
    D=dict(d=d,variant=variant,shape=dims,products=len(W),uniform_circuit=original,best=label,linear=original if label=='uniform' else summary[label]['linear'],
           modes=summary,dense_output_checks=3*a*c,merge_profiles=[[r[3] if r else None for r in menu] for menu in menus])
    D['classical_margin_normalized']={k:(a*b*c-len(W))*(2*k-1)-(D['linear']-a*c*(b-1)) for k in (2,3,4)}
    family=variant.upper() if variant in ('e12','e12-c17','e20') else 'C26'
    Path(f'{family}-FIXED-PORTFOLIO-d{d}-{variant}.json').write_text(json.dumps(D,indent=2)+'\n')
    print({k:v for k,v in D.items() if k not in ('modes','merge_profiles')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 14,sys.argv[2] if len(sys.argv)>2 else 'c26')
