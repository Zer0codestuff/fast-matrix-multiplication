"""All Q(m) coefficients of the bulk triangle model after E20 corrections."""
import json
from time import perf_counter
from pathlib import Path
from itertools import product
import five_cut_symbolic as z
from five_cut_symbolic import co
from five_cut_symbolic_relations import as_tuple
from edge_pair_symbolic_universal import setup
from partial_chain_symbolic import terminal_coords
HERE=Path(__file__).resolve().parent

def run():
    t0=perf_counter();f=setup();P=as_tuple(next(x['pivot'] for x in json.load(open(HERE/'five-cut-symbolic-relations.json')) if x.get('factor')==0))
    def y(j,k,a,b,u,v):
        x=co(6,j,('bulk_y',(a,b),k),u,v)
        if j==0:x+=(1 if k in (0,3) else -1)*co(6,0,P,u,v)/3
        return x
    def abstract(j,T,u,v):
        t,(i,h,k),b=T
        def yy(c,v0,v1):return y(j,c,v0,v1,u,v)
        sign=-1 if j==0 and b==3 else 1
        if t=='triangle_cube':return sign*(yy(b,i,h)+yy(b,h,k)+yy(b,k,i))
        a,c=(2,1) if b==0 else (1,2)
        if j==0:return sign*(yy(a,h,k)+yy(c,k,i)-yy(b,i,h))
        if j==1:return yy(a,i,h)+yy(c,h,k)-yy(b,k,i)
        return yy(a,k,i)+yy(c,i,h)-yy(b,h,k)
    out={}
    for t,b,j in product(('triangle','triangle_cube'),(0,3),range(3)):
        T=t,(6,7,8),b;ct=0
        for u,v in terminal_coords(T,j,[set(),set(),{(0,2)}]):
            assert f(j,T,u,v)==abstract(j,T,u,v),(j,T,u,v)
            ct+=1
        out[','.join(map(str,(t,b,j)))]=ct
    (HERE/'E20-pure-bulk-Qm-correspondence.json').write_text(json.dumps(dict(checks=sum(out.values()),parts=out),indent=2))
    print('zero Q(m) coefficient residuals',sum(out.values()),'sec',round(perf_counter()-t0,1),flush=True)
if __name__=='__main__':run()
