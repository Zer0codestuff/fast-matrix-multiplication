"""Reallocate each term's exact scalar to an input or transposed output map."""
from pathlib import Path
import math,json,sys
from fractions import Fraction as F
from collections import defaultdict
from rectangular_cse import load,optimize
from rectangular_forest import forest

def push(rows,weights,n,B):
    temp=[[(j,v*w) for j,v in row] for row,w in zip(rows,weights)]
    D=[1]*n
    for row in temp:
        for i,v in row:D[i]=math.lcm(D[i],v.denominator)
    out=[tuple((i,int(v*D[i])) for i,v in row) for row in temp]
    assert all(all(abs(c)<B for i,c in row) for row in out)
    assert all(tuple((i,F(c,D[i])) for i,c in row)==tuple(e) for row,e in zip(out,temp))
    return out,D

def run(name,which,method):
    dims,r,F0,w,file=load(name);m,n,p=dims
    n0=(m*n,n*p,p*m)[which]
    W,Fden=push(F0[which],w,n0,1<<53)
    if method=='forest':op=forest(W,n0,2,2)
    else:op=optimize(W,n0,2,2)
    op['entry_scalings']=sum(x!=1 for x in Fden)
    op['absorbed_rank_weights']=True
    op['matrix_source_additions']=op['additions']
    op['matrix_source_scalars']=op['scalars']+op['entry_scalings']
    op['circuit_additions']=op['additions']+(r-n0 if which==2 else 0)
    op['circuit_scalars']=op['matrix_source_scalars']
    # Unchanged maps, preserving existing outcomes. Only the original external
    # product scalings disappear (each embedded in exactly one map).
    old=json.loads(Path(f'FOREST-{name}-certificate.json').read_text())
    others=[x for t,x in enumerate(old['circuits']) if t!=which]
    totA=op['circuit_additions']+sum(x['circuit_additions'] for x in others)
    totS=op['circuit_scalars']+sum(x['scalars'] for x in others)
    A=dict(format=dims,rank=r,weight_destination_slot=which,source=file,
      denominators=Fden,exact_weighted_factor_equality=True,linear_ops=totA+totS,additions=totA,scalars=totS,
      gain_vs_unchanged_forest=old['certified_ops']['total_linear']-(totA+totS),
      changed=op,baseline=f'FOREST-{name}-certificate.json')
    Path(f'WEIGHT-{name}-{which}-{method}.json').write_text(json.dumps(A,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in A.items() if k not in ('changed','denominators')}),flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 2,sys.argv[3] if len(sys.argv)>3 else 'forest')
