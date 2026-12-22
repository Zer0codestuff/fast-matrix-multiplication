#!/usr/bin/env python3
from pathlib import Path
import json
from fmm_a2203_kernel_dissection_no_double_replay import f
import sympy as S
J=next(x for x in json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))if x['k']==17)
A=[tuple(tuple(map(int,v))for v in t)for t in J['terms']]
P=lambda a:(a[4],a[6]-a[7],a[8],a[11])
W=f([(P(a),b,c)for a,b,c in A])
alpha,beta,gamma=S.symbols('alpha beta gamma');t={5:alpha,7:beta,9:gamma};M=S.zeros(4,4)
for (i,j,k),v in W.items():
 if k==8:
    assert W.get((i,j,7),0)==-v;continue
 assert j in (3,4,5,6)
 M[i,j-3]+=t[k]*v
u0,u1,u2,u3=(S.eye(4)[:,i]for i in range(4))
eq=S.Matrix.hstack((alpha-gamma)*u2-(beta+gamma)*u3,alpha*u0,(alpha-gamma)*u2+beta*u1-(beta+gamma)*u3,gamma*u0+gamma*u1+(gamma-alpha)*u2)
assert M==eq
print(M,flush=True)
Path('FMM-A2205-L-paired-no-rankone-coefficients.json').write_text(json.dumps([[str(x)for x in r]for r in M.tolist()],indent=2)+'\n')
