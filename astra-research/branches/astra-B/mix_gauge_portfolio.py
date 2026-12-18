"""Select mixed exact factor circuits, charging product compensation jointly."""
from fractions import Fraction as F
from itertools import product
import sys,json
from pathlib import Path
from rectangular_cse import load

def run(shape,certs):
 dims,r,Fs,w0,src=load(shape);W=[abs(x) for x in w0];s=[{}, {}, {}]
 for q in map(Path,certs):
    if not q.is_file():continue
    J=json.loads(q.read_text());assert J['rank']==r and tuple(J['format'])==dims and J['source']==src
    for t,(X,a) in enumerate(zip(J['slots'],J['choices'])):
        O=next(q for q in reversed(X['gauge_options']) if q['tag']==a)
        V=tuple(map(F,O['output_gauges']));assert len(V)==r
        c=O['additions']+O['scalars'];old=s[t].get(V)
        if old is None or old[0]>c:s[t][V]=(c,X,a,q.name)
 assert all(s)
 G=[sorted(((q,w) for q,w in S.items()),key=lambda z:z[1][0]) for S in s]
 best=(sum(u[0][1][0] for u in G)+r,(),0);good=[]
 for (g0,o0),(g1,o1) in product(*G[:2]):
    pp=[w/(a*b) for w,a,b in zip(W,g0,g1,strict=True)];c01=o0[0]+o1[0]
    for g2,o2 in G[2]:
        c=c01+o2[0]
        if c>=best[0]:continue
        term=sum(a!=b for a,b in zip(pp,g2,strict=True));out=c+term;good.append((out,o0[3],o1[3],o2[3]));
        if out<best[0]:best=out,(o0,o1,o2),term
 val,tri,term=best;assert tri
 D=dict(format=dims,rank=r,source=src,choices=[o[2] for o in tri],best_linear_mix=val,adjusted_weight_count=term,
        origins=[o[3] for o in tri],slots=[o[1] for o in tri],portfolio_sizes=[len(z) for z in G],candidate_costs=sorted(good)[:8]);
 Path(f'PORTFOLIO-GAUGE-{shape}.json').write_text(json.dumps(D,separators=(',',':'))+'\n')
 print({k:v for k,v in D.items() if k!='slots'},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2:])
