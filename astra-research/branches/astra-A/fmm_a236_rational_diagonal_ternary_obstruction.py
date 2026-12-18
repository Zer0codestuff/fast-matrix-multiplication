"""Exact absolute-value obstruction for diagonal gauges even with per-product factor scaling."""
from fractions import Fraction as F
import argparse,json
from pathlib import Path

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);a=p.parse_args();Z=json.loads(a.seed.read_bytes());n=Z['n'];offs=[0,n[0],n[0]+n[1]];R=[];B={};C=None;A=[Z[k] for k in 'uvw']
 def add(v,w,s=1):
    for i,x in w.items():
        y=v.get(i,0)+s*x
        if y:v[i]=y
        elif i in v:del v[i]
 def e(k,h):
    l=(k+1)%3;i,j=divmod(h,n[l]);return {offs[k]+i:F(1),offs[l]+j:F(-1)}
 def prove(v,b,desc):
    t=len(R);R.append((dict(v),b,desc));x={t:F(1)}
    while v:
        h=min(v)
        if h not in B:
           c=1/v[h];B[h]=({k:c*w for k,w in v.items()},c*b,{k:c*w for k,w in x.items()});return None
        q,r,s=B[h];g=-v[h];add(v,q,g);b+=g*r;add(x,s,g)
    if b:return dict(nonzero_rhs=str(b),support=[dict(row=R[k][2],weight=str(w),coeffs=[(i,str(v)) for i,v in R[k][0].items()],rhs=R[k][1]) for k,w in sorted(x.items())])
    return None
 for r in range(Z['m']):
    V={};b=0
    for k in range(3):
        w=[(j,int(x)) for j,x in enumerate(A[k][r]) if x];assert w and all(abs(x) in (1,2) for j,x in w)
        u,y=w[0];y=int(abs(y)==2);E=e(k,u);add(V,E);b-=y
        for j,x in w[1:]:
            v=e(k,j);add(v,E,-1)
            C=prove(v,y-int(abs(x)==2),dict(term=r,mode=k,entry=j,anchor=u))
            if C:break
        if C:break
    if C:break
    C=prove(V,b,dict(term=r,product_reweight_constraint=True))
    if C:break
 if C:
    assert sum(F(x['weight'])*x['rhs'] for x in C['support'])==F(C['nonzero_rhs'])
    for i in range(sum(n)):assert not sum(F(x['weight'])*F(dict(x['coeffs']).get(i,'0')) for x in C['support'])
 out=dict(source=str(a.seed),axes=n,linear_rank=len(B),equations_considered=len(R),ternary_diagonal_feasible=C is None,certificate=C,
  scope='Obstruction applies to all diagonal global gauges over Q or R, with each individual product freely reweighted across its three forms subject to product coefficient unchanged. Signed permutations around a diagonal matrix are also covered. Non-diagonal projective term-wise gauges are not covered.')
 with a.out.open('x') as q:json.dump(out,q,indent=2);q.write('\n')
 print(out,flush=True)
if __name__=='__main__':main()
