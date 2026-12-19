"""Full exact linear screen for a proportional ternary dyad merger inside a nonlinear fixed-factor fiber."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from collections import Counter, defaultdict
import json,operator, argparse, time
from fmm_a06_quotient_flip import Elim
from fmm_a270_same_factor_simultaneous_semisimple import tensor


def diff(a,b,t):
 return {i:z for i in a.keys()|b.keys() if (z:=a.get(i,0)+t*b.get(i,0))}

def feasible(M):
 E=Elim([])
 for w in M:
    v,c=E.reduce(w)
    if not v:continue
    for p in v:
       if p:break
    else:return False,0
    E.hist[p]=({k:w/v[p] for k,w in v.items()},{});
 return True,len(E.hist)

def raw_dyad(Z,T):
 axes=Z['variable_axes'];R=T['m'];L=R-275;B=Z['ambient_dyad_bases'];M=[{} for s in range(R)];D=Z['affine_linear_nullity'];Y=[{0:F(v)} if F(v) else {} for v in Z['constant_point']]
 for j,vec in enumerate(Z['kernel_basis'],1):
    for i,x in vec:Y[i][j]=F(x)
 for (r,i,j),v in zip(Z['variables'],Y):
    if not v:continue
    a,b=B[r-275];S=tensor(a[i],b[j]);W=M[r]
    for k,c in S.items():W[k]=diff(W.get(k,{}),{q:c*x for q,x in v.items()},1)
 for r in range(275):M[r]={k:{0:F(x)} for k,x in tensor(*[T[h][r] for h in axes]).items()}
 return [{k:v for k,v in w.items() if v} for w in M]

def dump_row(w):return [[j,str(x)] for j,x in sorted(w.items())]

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(Path(Z['source']).read_bytes());R=T['m'];M=raw_dyad(Z,T);D=Z['affine_linear_nullity'];N=[];stat=Counter();t0=time.monotonic()
 for s in range(275,R):
    for r in range(s):
       if not(M[s].keys() & M[r].keys()):continue
       for sign in (-1,1):
          C=[diff(M[r].get(k,{}),M[s].get(k,{}),sign) for k in M[r].keys()|M[s].keys()];C=[q for q in C if q]
          stat['tested_with_possible_support']+=1
          if any(len(v)==1 and 0 in v for v in C):continue
          ok,rk=feasible(C)
          if ok:N.append(dict(slots=[r,s],sign=sign,rank=rk,eq=[dump_row(w) for w in C]));stat['feasible_linear_systems']+=1
 E=set()
 for M0 in M[275:]:
    for w in M0.values():
       if len(w)==1 and 0 in w:continue
       e=tuple((j,v) for j,v in sorted(w.items()));
       if e and e[0][1]<0:e=tuple((j,-v) for j,v in e)
       E.add(e)
 print(dict(fixed_axis=Z['fixed_axis'],stats=stat,variable_slopes=len(E),elapsed=time.monotonic()-t0),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=Z['source'],dyad_fiber=str(a.source),fixed_axis=Z['fixed_axis'],pair_axes=Z['variable_axes'],stats=stat,mergers=N,unique_ternary_dyad_expressions=[[[j,str(x)] for j,x in r] for r in sorted(E)],scope='All candidate equal or opposite nonzero pair dyads, including one anchor + one variable slot, for which the exact full nonlinear fixed-axis fiber linear equations admit a candidate. Rank-one and ternary constraints must still be imposed. Any pair merger between ternary dyads requires equality up to sign.'),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
