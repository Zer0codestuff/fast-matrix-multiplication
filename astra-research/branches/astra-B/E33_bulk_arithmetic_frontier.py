"""Find scalar-operation crossovers separately from E33's rank crossover."""
from pathlib import Path
from math import comb
from itertools import permutations
import sys,json,gc
from compile_E33_bulk_arithmetic import rebate
from evaluate_mod_fmm import live

def main():
    H=Path(__file__).parent;R=[]
    for f in sorted(H.glob('LITA-SQUARE-ARITHMETIC-n*-full.json')):
        D=json.loads(f.read_text());n=D['n'];m=2*n
        if n<26:continue
        T,O,_=rebate(m);dr=[sum(live(t,o)[1].values()) for t,o in zip(T,O)];Reb=len(O[0])
        del T,O;gc.collect()
        k=2*n-2;q=D['products'];d0=D['direct']
        rt=48*q-60*k
        sd=16*sum(d0)+(q-3*k)*169+3*k*40
        shape=min((sum( min(16*a+q*b,n*n*b+48*a) for a,b in zip(d0,P)) for P in set(permutations((55,57,57)))))
        assert sd<=shape
        rank=rt+Reb;L=sd+sum(dr)+rank-4*m*(m-1)
        oldr=16*comb(m,3);oldl=106*comb(m,3)+11*m*(m-1)
        slope=r0=rank-oldr;base=L-oldl
        winning=[b for b in range(1,65) if base+(2*b-1)*slope<0]
        row=dict(m=m,inner=n,r=rank,linear=L,pinned_rank=oldr,pinned_linear=oldl,
            scalar_saving=oldr+oldl-rank-L,rank_saving=oldr-rank,winning_classical_square_inner_leaf_sides_through64=winning)
        proj=H/f'E33-MASKED28-BULK-ARITHMETIC-m{m}-full.json'
        if proj.exists():
            Z=json.loads(proj.read_text());row['specialized_compiler_linear']=Z['bulk_linear']
            row['specialized_scalar_saving']=oldr+oldl-Z['bulk_products']-Z['bulk_linear']
        R.append(row)
    data=dict(scope='Pinned explicit Steiner T_m, fused rank48/LITA(n) with 28 masked outer leaves; arithmetic compares identical raw directed colour inputs',results=R)
    (H/'E33-BULK-ARITHMETIC-FRONTIER.json').write_text(json.dumps(data,indent=2)+'\n')
    print(R,flush=True)
if __name__=='__main__':main()
