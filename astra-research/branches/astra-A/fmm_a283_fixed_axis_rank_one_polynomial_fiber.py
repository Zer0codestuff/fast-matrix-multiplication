"""Exact rank-one minors of the fixed-axis affine dyad parameter space, component split."""
from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import json, argparse, time,sympy as s
from fmm_a280_fixed_u_affine_slice_decomposition import decom

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=45);a=p.parse_args();Z=json.loads(a.source.read_bytes());D=Z['affine_linear_nullity'];V=s.symbols(f'X:{D}');B=list(map(s.Rational,Z['constant_point']));R=defaultdict(dict);M=defaultdict(list)
 for i,v in enumerate(Z['kernel_basis']):
    for k,j in v:B[k]+=s.Rational(j)*V[i]
 for (r,i,j),c in zip(Z['variables'],B):R[r][i,j]=c
 P={};G=[{v} for v in V];count=Counter()
 for r,A in R.items():
    u=list(sorted({i for i,j in A}));v=list(sorted({j for i,j in A}));
    for i,k in combinations(u,2):
      for j,l in combinations(v,2):
        e=s.expand(A[i,j]*A[k,l]-A[i,l]*A[k,j]);
        if not e:continue
        count['nonzero_raw_minors']+=1
        h=s.Poly(e,*V).monic().as_expr();P.setdefault(h,[]).append([r,i,k,j,l]);S=h.free_symbols;G=[w for w in G if not w&S]+[set().union(*(w for w in G if w&S))]
 result=[];start=time.monotonic()
 for C in sorted(G,key=lambda v:(len(v),min(map(str,v)))):
    F=[v for v in P if v.free_symbols<=C];D,c,n=decom(F,sorted(C,key=str),start,a.seconds)
    Y=[dict(free=list(map(str,x['free'])),substitutions={str(i):str(v) for i,v in x['substitutions'].items()},branch_trace=x['branch_trace'],residual=list(map(str,x['residual'])),reason=x.get('reason')) for x in D]
    result.append(dict(vars=sorted(map(str,C)),equations=list(map(str,F)),counts=c,nodes=n,branches=Y));print(dict(component=len(C),equations=len(F),counts=c,nodes=n,branches=len(Y),elapsed=time.monotonic()-start),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],dyad_fiber=str(a.source),fixed_axis=Z['fixed_axis'],nonzero_rank_one_minors=count,components=result,completely_linear=all(not x['residual'] for y in result for x in y['branches']),raw_equations=[dict(polynomial=str(u),minors=v) for u,v in P.items()],scope='All rank≤1 minors on every slot matrix are imposed, after exact linear parametrization and rigorous factor subspace confinement. Product split into connected components; any unsolved polynomial branches retained.'),q,indent=2);q.write('\n')
if __name__=='__main__':main()
