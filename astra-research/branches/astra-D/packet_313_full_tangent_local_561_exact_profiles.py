"""Rigorous all-parameter 561 valuation profile and four integral-ring minimum witnesses."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import json,math
from sympy import symbols,Poly,ZZ,cancel
from audit_F_DPS201_reparam_local_diagonal import K,u,ff
from packet_313_dirty_nonflip_family import sc,score
from audit_F_DPS201_punctured_strassen import rnorm
from verify_tensor import read,check

def main():
    H=json.load(open('packet_313_full_tangent_local_561_rational_result.json'))
    V=[[[ff(v) for v in f] for f in t] for t in H['factors']]
    x,s=symbols('u s')
    polys=[];witnesses=[]
    for j,T in zip(H['support'],V):
        F=[set(v for v in f if v) for f in T]
        G={Poly(cancel(9*s*(a*b*c).as_expr().subs(x,4*(1-s))),s,domain=ZZ) for a,b,c in product(*F)}
        g=[math.gcd(*(int(f.nth(k)) for f in G)) for k in range(3)]
        assert all(r.degree()<=2 for r in G)
        polys.append(g)
        witnesses.append(dict(term=j,scaled_Laurent_content=g,num_primitive_coefficients=len(G),
                              examples={str(k):str(next((r.as_expr() for r in G if abs(r.nth(k))==g[k]),None)) for k in range(3)}))
    print('9*s scaled coefficient gcd in powers 0,1,2:',polys,flush=True)
    assert polys==[[0,1,1],[9,1,0],[27,9,0],[9,1,1],[0,9,1]],polys
    def val(c):
        assert c
        i=0
        while c%3==0:i+=1;c//=3
        return i
    def necessary(poly,k):
        return max(0, -min(val(c)-2+k*(i-1) for i,c in enumerate(poly) if c))
    base,orig,_,_,sha=read(Path('FMM-D13-313-35-dirty-scheme.json'))
    ans=[];cases=[]
    for k in range(-5,9):
        for sg in (-1,1):
            t=4*(1-sg*Q(3)**k);U=sc(V,t)
            _,g=score(U)
            ex=[n for n,d in g]
            assert ex==[necessary(t,k) for t in polys],(k,sg,ex)
            if k not in (1,2):continue
            R=list(orig)
            for i,f in zip(H['support'],U):w,g=rnorm(f);R[i]=(w,*g)
            out=Path(f'FMM-D19-local-561-at-{t}.json')
            R0=dict(format='fmm-terms-v1',shape=base,rank=len(R),ring='Z[1/3]',layout='trace',
                    terms=[dict(weight=str(w),vectors=f) for w,*f in R])
            out.write_text(json.dumps(R0,separators=(',',':'))+'\n')
            ss,F,_,_,hash0=read(out);r=check(ss,F,'Z[1/3]',Path.cwd()/'verify_u64.run')
            assert r['violations']==0
            z=dict(k=k,sign=sg,t=str(t),local_exponents=ex,verified=r,sha=hash0,file=out.name)
            ans.append(z);print(z,flush=True)
    D=dict(exact_parameter_condition='s=1−t/4=±3^k (terms 3 and 96 include s/9 and 1/s)',possible_integer_penalty_formula='terms 3,96,207,278,283: max(2,2−k),max(2,k),max(0,k−1),max(2,k,2−k),max(0,2−k)',
           witnesses=witnesses,exact_minimum=[5,4,7],substitutions=ans)
    Path('packet_313_full_tangent_local_561_exact_profiles_result.json').write_text(json.dumps(D,indent=2)+'\n')
if __name__=='__main__':main()
