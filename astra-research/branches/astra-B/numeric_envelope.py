"""Exact coefficient-growth check; not a floating-point stability guarantee."""
from pathlib import Path
from fractions import Fraction as F
import json,sys
from rectangular_cse import load
from eval_fmm_circuit import Linear

def run(cert):
 J=json.loads(Path(cert).read_text());m,n,p=J['format'];small=f'{m}x{n}x{p}';_,r,Fs,W,_=load(small)
 maps=[Linear.load(X,t,n0) for X,t,n0 in zip(J['slots'],J['choices'],[m*n,n*p,p*m],strict=True)]
 G=[g for l,g in maps];a=[sum(abs(y) for i,y in f) for f in Fs[0]];b=[sum(abs(y) for i,y in f) for f in Fs[1]]
 E=[F(0)]*(p*m);Q=[F(0)]*(p*m)
 for i,(w,u,v,c) in enumerate(zip(W,a,b,Fs[2],strict=True)):
    ga,gb,gc=[g[i] for g in G];adj=w/(ga*gb*gc)
    t0=abs(w)*u*v;t1=abs(adj)*(ga*u)*(gb*v)*gc
    assert t0==t1
    for k,x in c:E[k]+=abs(x)*t0;Q[k]+=abs(x)*t1
 assert E==Q
 scales=[]
 for X,t,(L,g) in zip(J['slots'],J['choices'],maps):
    z=[b for row in L.nodes[L.n:] for op,a,b in [row] if op=='scale']
    if not z:scales.append(dict(count=0));continue
    scales.append(dict(count=len(z),min=str(min(z)),max=str(max(z)),max_numerator_bits=max(x.numerator.bit_length() for x in z),
                       max_denominator_bits=max(x.denominator.bit_length() for x in z)))
 Z=dict(certificate=Path(cert).name,rank=r,shape=[m,n,p],max_termwise_growth=str(max(E)),mean_termwise_growth=str(sum(E)/len(E)),
        exact_growth_equals_ungauged=True,computed_scale_ranges=scales)
 print(json.dumps(Z));return Z
if __name__=='__main__':
 out=[run(p) for p in sys.argv[1:]]
 Path('NUMERIC-ENVELOPES.json').write_text(json.dumps(out,indent=2)+'\n')
