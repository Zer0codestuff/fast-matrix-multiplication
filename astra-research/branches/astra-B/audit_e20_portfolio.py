"""Independent coefficientwise audit of the E20 d13 hybrid/gauged circuit."""
from pathlib import Path
from fractions import Fraction as F
import json,sys,random
from e12_circuit import circuit
from splice_e20_d13 import trace_map,symbolic

def run(name):
 d=13;D=json.loads(Path(name).read_text());shape,T,out,W,*_=circuit(d,variant='e20')
 assert D['format']==shape and D['rank']==len(W)
 X=[];O=[];R=[];AA=SS=0;counts=[]
 for p,(c,slot,tag) in enumerate(zip(T,D['slots'],D['choices'],strict=True)):
    opt=next(q for q in reversed(slot['gauge_options']) if q['tag']==tag)
    G={i:F(x) for i,x in opt['gauges']};assert all(x>0 for x in G.values())
    A=0;S=set();extra=0
    for i,rec in slot['trace_nodes']:
        if rec is None:extra+=G[i]!=1;continue
        A+=len(rec)-1
        for k,q in rec:
            h=abs(F(q)*G[i]/G[k])
            if h!=1:S.add((k,h))
    if p==2:A+=len(W)-c.n
    SS+=len(S)+extra;AA+=A
    assert opt['additions']==A and opt['scalars']==len(S)+extra
    Z,oo,g=trace_map(slot,opt,c.n,shape[0]);X.append(Z);O.append(oo)
    assert all(x>0 for x in g)
    R.append([F(a)/h for a,h in zip(D['reference_ratios'][p],g,strict=True)])
    old,new=symbolic(c,out[p]),symbolic(Z,oo)
    for i,j,z in zip(out[p],oo,R[p],strict=True):
        x=old[abs(i)];y=new[abs(j)];q=z*(1 if i*j>0 else -1)
        assert x=={k:q*v for k,v in y.items()},(p,i,j,z)
    counts.append(dict(additions=A,scalars=len(S)+extra))
    print('audited coefficientwise',p,len(W),counts[-1],flush=True)
 V=[w*a*b*c for w,a,b,c in zip(W,*R,strict=True)]
 term=sum(abs(v)!=1 for v in V)
 assert term==D['adjusted_weight_count'] and AA+SS+term==D['best_linear_mix']
 g=random.Random(63113);L=X[2].live(O[2])[0]
 for it in range(3):
    i0=[[F(g.randint(-5,5),g.randint(1,7)) for _ in range(c.n)] for c in X[:2]]
    med=[a*b*w for a,b,w in zip(X[0].evaluate(i0[0],O[0]),X[1].evaluate(i0[1],O[1]),V,strict=True)]
    A,B,C=shape;ref=[sum(i0[0][i*B+j]*i0[1][j*C+k] for j in range(B)) for k in range(C) for i in range(A)]
    assert X[2].transpose(med,O[2],L)==ref
 D0=dict(shape=shape,products=len(W),linear=AA+SS+term,additions=AA,trace_scales=SS,product_scales=term,phases=counts,coefficient_forms=3*len(W),dense_outputs=3*shape[0]*shape[2],source=name)
 p=Path(Path(name).stem+'-AUDIT.json');p.write_text(json.dumps(D0,indent=2)+'\n');print(D0,flush=True)
if __name__=='__main__':run(sys.argv[1])
