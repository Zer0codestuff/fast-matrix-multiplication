from pathlib import Path
from itertools import product, permutations
from collections import Counter, defaultdict
from fractions import Fraction as Q
import sys,json
sys.dont_write_bytecode=True
B=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(B/'f316-replay'))
from check_signed_DPS_atom_and_twirl import load,norm
T=load()
P=list(permutations(range(4)))
C=[Counter((p[0],p[r])for p in P) for r in (1,0)]

def direct(r,s):
    R=defaultdict(Q)
    for (p,i),m in C[r].items():
        for (q,l),n in C[s].items():
            prob=Q(m*n,24**2)
            for u,v,w in T:
                z=prob*w[4*q+p]**2 # w trace = w[out column, out row]
                if not z:continue
                V={(k,h):(u[4*i+k]*v[4*h+l], (1<<k) ^ (1<<h)) for k,h in product(range(4),repeat=2)}
                for (k,h),(kk,hh) in product(V,repeat=2):
                    a,x=V[k,h];b,y=V[kk,hh]
                    if x==y and a and b:R[k,h,kk,hh]+=z*a*b
    return permute(R)

def permute(R):
    S=defaultdict(Q)
    for (k,h,kk,hh),m in R.items():
        for p in P:S[p[k],p[h],p[kk],p[hh]]+=m/24
    a,b,c,d=S[0,0,0,0],S[0,0,1,1],S[0,1,0,1],S[0,1,1,0]
    for k,h,kk,hh in product(range(4),repeat=4):
        expected=0
        if (k,h)==(kk,hh):expected=a if k==h else c
        elif k==h and kk==hh:expected=b
        elif k==hh and h==kk:expected=d
        assert S[k,h,kk,hh]==expected
    return a+3*b,a-b,c+d,c-d

def frob():
    R=defaultdict(Q)
    for i,l in product(range(4),repeat=2):
        for u,v,w in T:
            z=norm(w)/16
            V={(k,h):(u[4*i+k]*v[4*h+l], (1<<k) ^ (1<<h))for k,h in product(range(4),repeat=2)}
            for (k,h),(kk,hh) in product(V,repeat=2):
                a,x=V[k,h];b,y=V[kk,hh]
                if x==y and a and b:R[k,h,kk,hh]+=z*a*b
    return permute(R)

doc=json.loads((B.parent/'astra-D'/'verify-D825-DPS48-random-signed-orientation-variance.json').read_text())
obs=[direct(r,s)for r,s in product(range(2),repeat=2)]
ff=frob()
assert list(map(str,ff))==doc[0]['amplification_block_eigenvalues']
assert [str(x) for y in obs for x in y]==doc[1]['amplification_block_eigenvalues']
for row in doc:
    u,f,h=map(Q,(row['u'],row['amplification'],row['forcing']))
    per=Q(row['binary_RMS_base']); assert per**4>f
    if u:
        if row['mode']=='max-entry':
            assert f<1 and max(Q(1),h/(u*u*(1-f)))<Q(18 if u>Q(1,256) else 17)**2
        else:
            assert f>1 and 1+h/(u*u*(f-1))<13**2
res=dict(status='PASS',entry_exact=[list(map(str,x))for x in obs],Frob_exact=list(map(str,ff)),inner_entries_checked=5*256,
         amplified_u_points=6,physical_outer_permutation_count=24**2,interior_permutation_count=24)
print(json.dumps(res,indent=2))
