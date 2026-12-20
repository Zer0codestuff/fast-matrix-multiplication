"""GL4^3-invariant term survival at regular parameter points of mixed DPS charts."""
from pathlib import Path
from flint import fmpq,fmpq_poly
from scout_DPS48_mixed_intertwiner import load
from scout_DPS48_surface_puiseux_limits import build
from audit_DPS48_puiseux_necklace_boundary import runs,prep
from audit_DPS48_puiseux_invariant_boundary import invariants
from audit_DPS48_surface_pair_minors import ctx,mono,S,T,jpoly
import json,time,sys

def main():
    H=list(load());V=[];tt=time.monotonic();domain={('F37',3):[T,2*S-1],('linear',3):[T,8*S-1,8*S+1]}
    for name,W in (H[4],H[3]):
        K=build(name,W);D=invariants(K,3)+runs(prep(K),set(range(48)));L=[[]for i in range(48)]
        for tag,O in D:
            x=min(O);Y=sum((mono(a,t-x)for t,(a,b)in O.items()),ctx.constant(0))
            E=Y
            for f in domain[name[:2]]:
                while True:
                    a,b=divmod(E,f)
                    if b:break
                    E=a
            E=E/E.leading_coefficient()
            for r in tag[:1 if len(tag)==1 else 2]:
                L[r].append((tag,E))
        Z=[]
        for r,U0 in enumerate(L):
            U=sorted(U0,key=lambda q:(q[1].total_degree(),len(q[1])))
            if not U:Z.append(dict(slot=r,proof='none',invariants=0));continue
            if U[0][1].total_degree()==0:Z.append(dict(slot=r,proof='constant',cert=U[0][0],invariants=len(U)));continue
            gcd=None;cert=[]
            for j,(A,p) in enumerate(U):
                for B,q in U[j+1:]:
                    R=p.resultant(q,'t')
                    if not R:continue
                    G=fmpq_poly([R.to_dict().get((k,0),0)for k in range(R.degrees()[0]+1)])
                    g0=gcd;gcd=G if gcd is None else gcd.gcd(G)
                    if g0!=gcd:cert.append([A,B,[str(q0)for q0 in G.coeffs()]])
                    if gcd.degree()==0:break
                if gcd is not None and gcd.degree()==0:break
            Z.append(dict(slot=r,invariants=len(U),proof='resultants'if gcd is not None and gcd.degree()==0 else 'open',cert=cert,gcd=None if gcd is None else [str(q)for q in gcd.coeffs()]))
        print(name,[(a,[Q['slot']for Q in Z if Q['proof']==a])for a in ('constant','resultants','open','none')],time.monotonic()-tt,flush=True)
        V.append(dict(curve=name,slots=Z))
        Path('DPS48-SURFACE-REGULAR-TERM-SURVIVAL.json').write_text(json.dumps(V,indent=2)+'\n')
if __name__=='__main__':main()
