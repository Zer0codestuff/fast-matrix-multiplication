"""Find exact required first outward bridge rays for the six globally growing abstract envelopes."""
import itertools as it,json,collections as co,gzip
from pathlib import Path
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
def main():
 P=json.load(gzip.open('FMM-A1315-integral-portal-global-flip-isolation-result.json.gz','rt'))['packet_basis']
 S=m.evaluation(m.A['base']);E=json.loads(Path('FMM-A1370-smallest-exact-global-two-plus-envelope-result.json').read_text())['global_envelopes']
 F=[]
 for seed in E:
    I=[i for X in seed['slots']for i in X];A=[]
    for h in range(3):
        L=[S[i][h]for i in I];r0,_=dependencies(L);r=len(r0)
        for k,U in enumerate(P):
            if k in seed['initial']:continue
            R=[S[i][h]for i in U['bases'][h]]
            p,W=dependencies(L+R)
            if len(p)==r+len(R):continue
            for c in W:
                v={}
                for i,z in c.items():
                    if i>=len(L):m.add(v,R[i-len(L)],z)
                if not v:continue
                coeff=[]
                for l in range(1,len(L)+1):
                    for J in it.combinations(range(len(L)),l):
                        # coordinate_target is a raw sparse solver; use same encoding on both sides.
                        w=coordinate_target([L[j]for j in J],v)
                        if w is not None:coeff.append([[I[J[i]],str(z)]for i,z in w.items()])
                    if coeff:break
                assert coeff
                A.append(dict(mode=h,packet=k,slots=U['I'],coords=[[i,str(z)]for i,z in sorted(v.items())],native=len(coeff[0]),expressions=coeff))
    C=co.Counter((x['mode'],len(x['slots']),x['native'])for x in A)
    print(I,'contacts',len(A),[(k,v)for k,v in sorted(C.items())],flush=True)
    F.append(dict(origin=I,contacts=A))
 with Path('FMM-A1374-exact-first-contact-requirements-result.json').open('x')as file:json.dump(F,file,indent=2)
if __name__=='__main__':main()
