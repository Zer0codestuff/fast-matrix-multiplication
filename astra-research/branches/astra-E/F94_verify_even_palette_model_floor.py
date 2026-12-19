"""Prove mixed even-size/matching policy pressure cannot beat a tight certified model floor."""
from flint import arb,fmpq,ctx
from fractions import Fraction as Q
from pathlib import Path
import json,sys
from F90_bounded_lattice_paired_pressure import increment
p=Path(__file__).parent
ctx.prec=220

def run(K):
 J=next(z for z in json.loads((p/'F94-LITA-30-P4-EXACT-POLICY-ITERATION.json').read_text())if z['levels']==K);up=Q(J['omega_certified']);lo=up-Q(1,10**10);o=arb(fmpq(lo.numerator,lo.denominator));Y=arb(30)**o
 R=11874;P=209;B0=(Y-R)/P;assert B0>-1 and B0<0
 V={};
 for n in range(8,90,2):
    if n==30:continue
    d=n//2;R0=(n**3+9*n*n+17*n+12)//3;P0=d*d-d-1
    diff=B0-(arb(n)**o-R0)/P0;assert diff>0,(n,diff);V[n]=str(diff.lower().fmpq())
 tail=arb(90)**(3-o)-3;assert tail>0
 x=Q(str((arb(2)**(o/3)).lower().fmpq()));y=Q(str(Y.upper().fmpq()));W={tuple(z['type']):int(z['weight'])for z in J['states']};H=[]
 for S in sorted(W):
    nxt=[W.get(increment((0,*S),i))for i in range(3)];delta=[x*w-2*W[S]if w is not None else None for w in nxt];g=Q(0)
    for i in range(3):
       e=sum(min(0,w)for k,w in enumerate(delta)if k!=i and w is not None);m=min(0,delta[i])if delta[i] is not None else 0;g+=min(e,m)
    rem=(R*W[S]+P*g-y*W[S])/W[S];assert rem>0,(S,rem);H.append(rem)
 A=dict(scope='exact lower on volume pressure only, all even LITA sizes, any P4 chart per state, same bounded latent alphabet (not a tensor rank lower or a computational lower)',levels=K,state_count=len(W),omega_floor=str(lo),omega_upper=str(up),width=str(up-lo),display=[float(lo),float(up)],each_n_diff_lower=V,tail_gt0=str(tail.lower().fmpq()),row_slack_lower=str(min(H)),twopow_lower=str(x),npow_upper=str(y));print({k:v for k,v in A.items()if k!='each_n_diff_lower'},flush=True)
 (p/f'F94-LITA-EVEN-PALETTE-PRESSURE-FLOOR-K{K}.json').write_text(json.dumps(A,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
