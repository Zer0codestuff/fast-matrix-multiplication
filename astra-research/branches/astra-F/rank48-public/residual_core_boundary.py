#!/usr/bin/env python3
"""The fixed 14-product projected core cannot be extended integrally by only two more products."""
from fractions import Fraction as F
from collections import Counter
import json,itertools,sys
from pathlib import Path
from math import lcm,gcd
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent))
from lift_core import *
from find_rank3_completion import system,solve
from mod8_family_obstruction import kernel

def primitive(row):
    weight=F(1); X=[]
    for f in row:
        d=lcm(*(x.denominator for x in f));r=[int(x*d) for x in f];g=gcd(*r);r=[x//g for x in r];weight*=F(g,d)
        X.append(r)
    return weight,X
def word(f):return sum((a&1)<<j for j,a in enumerate(f))
def matrix(a,b):return sum(b<<(8*i) for i in bits(a))
if __name__=='__main__':
    for name in sys.argv[1:] or ['4x4x4_48_201','4x4x4_48_canonical']:
        D0=json.loads((D/(name+'_residual_8cube.json')).read_text());R=D0['residual']
        X=[[[F(v) for v in m] for m in r] for r in D0['residual_rational_rank16']]
        C=[];nz=[]
        for i,r in enumerate(X):
            p,(a,b,c)=primitive(r)
            assert p==F(1,4) and all(t%2==0 for t in a[2:]+b[2:])
            A,B=[v//2 for v in a[2:]],[v//2 for v in b[2:]]
            assert bool(any(A))==bool(any(B))
            if any(A):C.append((A,B,c));nz.append(i)
        assert len(C)==14
        for i,j,k in itertools.product(range(6),range(6),range(8)):
            assert sum(a[i]*b[j]*c[k] for a,b,c in C)==R[64*(i+2)+8*(j+2)+k]
        records=[]
        for mode in [0,1]:
            J=[matrix(word(t[1-mode]),word(t[2])) for t in C]
            W=BinaryQuotient.build(J,48,0)
            targets=[]
            for a in range(2):
                q=sum((R[64*(a if mode==0 else b+2)+8*(a if mode==1 else b+2)+c]&1)<<(8*b+c) for b in range(6) for c in range(8))
                targets.append(q)
            target_proj=list(map(W.project,targets));qrank=len(system(target_proj))
            print(name,'A-top' if mode==0 else 'B-top','span rank',len(W.basis),'target quotient rank',qrank,'projected syndromes',list(map(hex,target_proj)),flush=True)
            W2=BinaryQuotient.build(J,48,targets[0])
            rec={'boundary_axis':mode,'native_column_rank_mod2':len(W.basis),'target_rows':list(map(hex,targets)),
                 'target_projected_syndromes':list(map(hex,target_proj)),'quotient_row_rank':qrank}
            if qrank==2:
                # Two dual masks annihilate every pre-existing term and read the two boundary rows as identity.
                wf=[]
                for b in range(2):
                    K=system([J[i] for i in range(len(J))]+targets)
                    # Solve transpose by simple independent quotient functionals.
                    Z=[(target_proj[0]>>j&1)|((target_proj[1]>>j&1)<<1) for j in range(len(W.free))]
                    f=solve(system(Z),1<<b);assert f is not None
                    dual=W.lift_dual(f)
                    assert all((dual&a).bit_count()%2==0 for a in J)
                    assert [(dual&a).bit_count()%2 for a in targets]==[j==b for j in range(2)]
                    wf.append(hex(dual))
                rec['dual_identity_masks']=wf
            records.append(rec)
        out={'source':name,'core_rank_one_terms_retained':nz,'core_dimension':[6,6,8],'core_terms':C,'cross_boundary_records':records}
        (D/(name+'_core_boundary.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
