"""Independent exact check of the rational Dumas–Pernet–Sedoglavic 4×4 rank-48 seed."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from math import comb
import re, json, hashlib
HERE=Path(__file__).resolve().parent
P=HERE.parents[2]/'.local/ref/renew/solven.json'
R=json.loads(P.read_text())['schemes'];Q=next(t for t in R if t.get('format')==[4,4,4] and t.get('rank')==48 and 'Q' in t['fields'] and t.get('source')=='Dumas-Pernet-Sedoglavic 2025')

def parse(s,letter):
    s=s.strip().replace(' ','');pattern=rf'([+-]?)(\d+(?:\.\d+)?(?:/\d+)?\*?)?({letter}\d+)'
    V={};h=0
    for M in re.finditer(pattern,s):
        assert M.start()==h,(h,s,M.group());h=M.end();p,k,t=M.groups();assert t not in V
        V[t]=(-1 if p=='-' else 1)*(F(k.removesuffix('*')) if k else F(1))
    assert h==len(s),(h,s);return V


def run():
    A=[];B=[]
    for i,rec in enumerate(Q['multiplications'],1):
        m,P0=rec.split('=');assert m.strip()==f'm{i}';p,q=P0.split(')*(');A.append(parse(p.strip()[1:],'a'));B.append(parse(q.strip()[:-1],'b'))
    C=[]
    for i,rec in enumerate(Q['elements']):
        c,s=rec.split('=');assert c.strip()==f'c{i//4+1}{i%4+1}';C.append(parse(s,'m'))
    assert len(A)==len(B)==48 and len(C)==16
    exact=0
    for i,j,u,v,w,z in product(range(1,5),repeat=6):
        r=sum(C[(i-1)*4+j-1].get(f'm{t+1}',0)*A[t].get(f'a{u}{v}',0)*B[t].get(f'b{w}{z}',0) for t in range(48))
        assert r==int(i==u and j==z and v==w),(i,j,u,v,w,z,r)
        exact+=1
    table=[]
    for m in range(4,143):
        R0=lambda n:(n**3+9*n*n+17*n+12)//3
        def lita(n):return R0(n) if n%2==0 else (2*n**3+21*n*n+28*n-33)//6
        v=[]
        # Matmul on the 2m (fused colour+vertex) coordinates, followed by padding/cropping of diagonal vertex blocks.
        for s,u in ((1,1),(2,7),(4,48),(8,336),(16,2304)):
            if s==1 and 2*m<8:continue
            n=(2*m+s-1)//s
            if n<9 and n%2 or n<8:continue
            v.append((u*lita(n),s,u,n))
        q,s,u,n=min(v);w=q+18*m*(m-1);p=16*comb(m,3);table.append(dict(m=m,fused_multiplier=q,outer_shape=s,outer_rank=u,inner_shape=n,inner_rank=lita(n),pinned=p,new=w,improvement=p-w))
    out=dict(confirmed_source=Q['source'],source_record=Q['file'],seed_calculation='exact rational coefficient polynomial identity',checked_coefficients=exact,seed_rank=48,
        compare_formula='R(T_m) <= min(R(M_2m), 7 R(M_m)) + 18m(m-1)',first_elementary_winner=next(x for x in table if x['improvement']>0),finite_scan=table)
    (HERE/'E33-rank48-seed-and-fused-colour-bound.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if not isinstance(v,list)},flush=True)
if __name__=='__main__':run()
