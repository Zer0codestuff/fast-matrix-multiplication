"""Arithmetic alternatives in the 39x43x53 split; exact dense circuit checks."""
from fractions import Fraction as F
from pathlib import Path
import json,random,sys
from compose_e20_additive import build,composed_adjoint
from e20_lane_adjoint import synth

def run():
 D=[]
 for aa,bb in [('fast','naive'),('naive','fast'),('naive','naive')]:
    shape,T,out,W,plan,metadata=build(aa,bb);a,b,c=shape;r=len(W)
    E0=sum(sum(t.live(u)[1].values()) for t,u in zip(T[:2],out[:2],strict=True));K=[]
    for mode in ('one','small'):
       Z,O=synth(T[2],out[2],W,mode);K.append((sum(Z.live(O)[1].values()),mode,Z,O))
    Z,O,j=composed_adjoint(shape,metadata);K.append((sum(Z.live(O)[1].values()),'factored',Z,O))
    S,mode,X,oo=min(K,key=lambda q:q[0]);lin=E0+S
    g=random.Random(63126)
    for _ in range(2):
       v=[[F(g.randint(-3,4),g.randint(1,5)) for _ in range(t.n)] for t in T[:2]]
       L,R=[t.evaluate(y,o) for t,y,o in zip(T,v,out)]
       got=X.evaluate([a*b for a,b in zip(L,R,strict=True)],oo)
       ref=[sum(v[0][i*b+j]*v[1][j*c+k] for j in range(b)) for k in range(c) for i in range(a)]
       assert got==ref
    data=dict(tail_modes=[aa,bb],shape=shape,products=r,linear=lin,adjoint=mode,dense_outputs=2*a*c)
    print(data,flush=True);D.append(data)
 B=json.loads(Path('E20-COMPOSED-39x43x53-PORTFOLIO.json').read_text())
 D.append(dict(tail_modes=['fast','fast'],shape=B['shape'],products=B['products'],linear=B['linear'],dense_outputs=B['dense_output_checks']))
 D.append(dict(tail_modes=['classical-tail','classical-tail'],shape=B['shape'],products=B['alternate_classical_tail']['combined_products'],
               linear=B['alternate_classical_tail']['combined_linear']))
 for k in range(1,13):
    K=[(x['products']*(2*k-1)+x['linear'],x['tail_modes']) for x in D]
    print('block',k,sorted(K),flush=True)
 V=dict(variants=D,block_best={k:min((x['products']*(2*k-1)+x['linear'],x['tail_modes']) for x in D) for k in range(1,13)})
 Path('E20-COMPOSED-MIXED-LEAVES.json').write_text(json.dumps(V,indent=2)+'\n')
if __name__=='__main__':run()
