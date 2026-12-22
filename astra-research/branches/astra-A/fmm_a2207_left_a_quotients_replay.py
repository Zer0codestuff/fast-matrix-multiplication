#!/usr/bin/env python3
from pathlib import Path
import json
from itertools import product
import sympy as S
Z=json.load(open('FMM-A2205-L-paired-no-rankone-coefficients.json'))
a,b,g=S.symbols('alpha beta gamma');M=S.Matrix([[S.sympify(v,locals={'alpha':a,'beta':b,'gamma':g})for v in r]for r in Z])
N1=M[[0,2],:];N0=M[[1,3],:]
assert N1==S.Matrix([[0,a,0,g],[a-g,0,a-g,-a+g]])
assert N0==S.Matrix([[0,0,b,g],[-b-g,0,-b-g,0]])
out=[]
for k,N,w in [(1,N1,a-g),(0,N0,b+g)]:
 n=0
 for z in product(range(2),repeat=3):
    K=N.subs(dict(zip((a,b,g),z)))
    bad=any(int(K[:,c:c+1].row_join(K[:,d:d+1]).det())%2 for c in range(4)for d in range(c+1,4))
    if not bad and any(int(x)%2 for x in K):
       assert not int(w.subs(dict(zip((a,b,g),z))))%2;n+=1
 out.append(dict(which=k,rows=[[str(v)for v in r]for r in N.tolist()],nonzero_rankone_binary_parameters=n))
Path('FMM-A2207-L-paired-a-quotients-audit.json').write_text(json.dumps(out,indent=2)+'\n')
print(out,flush=True)
