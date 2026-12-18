"""Injectivity of the universal 13-dimensional bulk edge factor maps."""
import json
from pathlib import Path
from time import perf_counter
from sympy import Poly,QQ,symbols
import five_cut_symbolic as z
from five_cut_symbolic import co,eval_at
from edge_pair_symbolic_universal import setup
from partial_chain_symbolic import terminal_coords
from certify_bulk_y_uniform_retraction import det
from obstruction_collision_packet_ranks import basis,P
HERE=Path(__file__).resolve().parent

def run():
    t0=perf_counter();f=setup();base=('edge',(6,7),0);out=[]
    def sw(u):return u[0],13-u[1] if u[1] in (6,7) else u[1]
    def ev(v):
        q=eval_at(v,21);return int(q.numerator)*pow(int(q.denominator),-1,P)%P
    for j in range(3):
        data=[]
        for u,v in terminal_coords(base,j,[set(),set(),{(0,2)}]):
            if max(u[1],v[1])>=8:continue
            R=[f(j,('edge',(6,7),i%12),u if i<12 else sw(u),v if i<12 else sw(v)) for i in range(24)]
            data.append(((u,v),R))
        data.sort(key=lambda t:(sum(map(bool,t[1])),t[0]));M=[[ev(v) for v in R] for _,R in data];ids=basis(M);r=len(ids)
        if r==13:
            MT=list(zip(*(M[i] for i in ids)));I=basis(MT);assert len(I)==13
            l=det([[data[i][1][k] for k in I] for i in ids]);assert l
            a,b=(Poly(q.as_expr(),symbols('m'),domain=QQ) for q in (l.numer,l.denom))
            obj=dict(mode=j,available_rows=len(data),dimension=r,rows=[data[i][0] for i in ids],columns=I,determinant=str(l),
                     numerator_integer_roots=[str(q) for q in a.ground_roots() if q.q==1],denominator_integer_roots=[str(q) for q in b.ground_roots() if q.q==1])
        else:obj=dict(mode=j,available_rows=len(data),dimension=r)
        out.append(obj);print(obj,'sec',round(perf_counter()-t0,1),flush=True)
    (HERE/'abstract-edge-pair-uniform-retraction.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run()
