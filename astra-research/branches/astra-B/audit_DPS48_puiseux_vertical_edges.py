"""Exact all-s necessity for termwise finite t=0 or t=infinity in two DPS surfaces."""
from pathlib import Path
from flint import fmpq,fmpq_poly
from scout_DPS48_mixed_intertwiner import load
from scout_DPS48_surface_puiseux_limits import build
from audit_DPS48_puiseux_necklace_boundary import runs,prep
from audit_DPS48_puiseux_invariant_boundary import invariants,vals,finite,ties
import json,time,sys

def main():
    H=list(load());V=[];tm=time.monotonic()
    for name,W in (H[3],H[4]):
        S=build(name,W);T=invariants(S,3)+runs(prep(S),set(range(48)));out=[]
        for d in (1,-1):
            G=None;cert=[]
            for tag,A in T:
                p=min(A,key=lambda i:d*i)
                if d*p>=0:continue
                f,g=A[p];f=f//f.gcd(g)
                n=G;G=f if G is None else G.gcd(f)
                if G!=n:cert.append(dict(tag=tag,exponent=p,leading_num=[str(c)for c in f.coeffs()],gcd=[str(c)for c in G.coeffs()]))
                if G.degree()==0:break
            roots=[]
            if G is not None:
                for Q,k in G.factor()[1]:
                    roots.append(dict(deg=Q.degree(),coeff=[str(c)for c in Q.coeffs()],root=(str(-Q[0]/Q[1])if Q.degree()==1 else None),mult=k))
            out.append(dict(t_boundary='0'if d==1 else 'infinity',gcd=[str(c)for c in G.coeffs()]if G is not None else None,cert=cert,roots=roots))
        R=dict(curve=name,invariants=len(T),edges=out);V.append(R)
        Path('DPS48-SURFACE-PUISEUX-VERTICAL-EDGES.json').write_text(json.dumps(V,indent=2)+'\n')
        print(name,[(U['t_boundary'],U['roots'])for U in out],time.monotonic()-tm,flush=True)
if __name__=='__main__':main()
