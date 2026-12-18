"""Symbolic factor-space retraction from odd LITA to the 21-variable coupled edge/defect tensor."""
from collections import Counter
from functools import lru_cache as memo
from itertools import product
from pathlib import Path
from time import perf_counter
from sympy import Poly,QQ,Symbol
import json,sys
from five_cut_symbolic import K,m,zero,one,eval_at
from certify_bulk_y_uniform_retraction import det
from obstruction_collision_packet_ranks import basis,P
HERE=Path(__file__).resolve().parent
FIX=(0,1,2);t=m;w=-t

def vs(*u):return sorted({q for q in u if q>=3})
def sum_names(u,F,all=True):
    g=vs(*u);return sum((F(i) for i in ((*FIX,*g) if all else (0,1,*g))),zero)+(m-len(g))*F(max(g,default=2)+1)

def coeff(r,s):
    def weight(i):return w if i==2 else one
    @memo(None)
    def X(b,i,j):
        a,c=divmod(b,2)
        if a==1 and i==2 or r!=(a,i):return zero
        if c==1 and j==2:return (-1 if s[0] else 1)/(-w)
        return (-1 if c else 1)/weight(j) if s==(c,j) else zero
    g=(X(0,0,0)+X(1,0,1)+X(2,1,0)+X(3,1,1))/3
    tot=-sum_names((r[1],s[1]),lambda k:X(3,k,k)-X(0,k,k),False)/w
    q=sum((X(b,2,2) for b in range(4)),zero)/4;h=X(3,2,2)-X(0,2,2)-tot
    last=g-4*(t-1)*q-h/2-X(0,2,2)
    @memo(None)
    def Y(b,i,j):
        x=last if b in (0,2) and j==2 else tot-last if j==2 else g-X(0,j,j) if b in (0,2) else X(3,j,j)-g
        return X(b,i,j)+(x if b<2 else -x)
    def H(b,i,j):
        return sum_names((r[1],s[1],i,j),lambda k:weight(k)*(Y(b,j,k)+Y(b,k,i)))/2
    def D(b,j):
        a,c=(0,2) if b==0 else (1,3)
        return sum_names((r[1],s[1],j),lambda k:weight(k)*(X(a,k,j)+X(c,k,j)))
    i,j=3,4;a,b,c,d=(Y(k,i,j) for k in range(4));ap,bp,cp,dp=(Y(k,j,i) for k in range(4));ui,uj=Y(1,i,i)+g,Y(1,j,j)+g;li,lj=Y(2,i,i)+g,Y(2,j,j)+g
    return (-c-d,b+d,a+c,-cp-dp,bp+dp,ap+cp,b+cp-g,li,lj,bp+dp+a+c+lj+ui,ap+bp+c+d+li+uj,
           2*(dp+g-H(3,i,j)),2*(d+g-H(3,j,i)),2*(ap+g-H(0,i,j)),2*(a+g-H(0,j,i)),c+g,cp+g,D(0,i),D(3,i),D(0,j),D(3,j))

def run():
    t0=perf_counter();A0=[(a,b) for a,b in product(range(2),range(7)) if (a,b)!=(1,2)];Q=[];T=[]
    for r,s in product(A0,A0):T.append((r,s));Q.append(coeff(r,s))
    def n(v):a=eval_at(v,14);return int(a.numerator)*pow(int(a.denominator),-1,P)%P
    Z=[[n(v) for v in x] for x in Q];ids=basis(Z);assert len(ids)==21;f=det([Q[i] for i in ids]);assert f
    a=Symbol('m');num,den=Poly(f.numer.as_expr(),a,domain=QQ),Poly(f.denom.as_expr(),a,domain=QQ);poles={int(x) for h in (num,den) for x in h.ground_roots() if x.q==1 and x>=2};assert not poles,poles
    D=dict(span=21,selected_rows=[T[i] for i in ids],determinant=str(f),domain='m=d−2 >=2',integer_zeros_poles_at_m_ge2=sorted(poles),elapsed_seconds=perf_counter()-t0)
    (HERE/'E36-odd-universal-edge-defect-injective-factor-map.json').write_text(json.dumps(D,indent=2)+'\n');print(D,flush=True)
if __name__=='__main__':run()
