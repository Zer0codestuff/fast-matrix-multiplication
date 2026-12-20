"""Linear strengthening of each hybrid OR; find then exactly validate dual weights."""
import argparse,collections,json
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
p=argparse.ArgumentParser();p.add_argument('paths',nargs='+');p.add_argument('--tag',required=True);a=p.parse_args()
out=[]
for file in a.paths:
 for E in json.load(open(file)):
    n=len(E['lines']);D=E['cuts'];e=E['external'];assert e==1
    C0=[np.array([int(i in d['J'])for i in range(n)],dtype=np.int64)for d in D]
    B0=[d['rank']-1 for d in D];C=[];B=[];S=[]
    for i,c in enumerate(C0):
        if B0[i]>0:C.append(c);B.append(B0[i]);S.append([i])
    for h in E['profiles']:
        if not h['obstruction']:continue
        J=h['saturated_indices']
        assert all(sum(h['m'][j]for j in D[i]['J'])==B0[i]for i in J)
        C.append(sum((C0[i]for i in J),np.zeros(n,dtype=np.int64)));B.append(sum(B0[i]for i in J)+1)
        S.append(J)
    r=linprog(-np.array(B),A_ub=np.stack(C).T,b_ub=np.ones(n),bounds=(0,None),method='highs')
    x=[Q(float(z)).limit_denominator(10000)for z in r.x]
    assert all(t>=0 for t in x)
    loads=[sum(t*int(c[i])for t,c in zip(x,C))for i in range(n)]
    exact=all(t<=1 for t in loads)
    lb=sum(t*b for t,b in zip(x,B))
    assert exact
    print(E['helpers'],E['axis'],lb,'valid',lb>17,flush=True)
    out.append(dict(helpers=E['helpers'],axis=E['axis'],bound=str(lb),closed=lb>17,
                    certificate=[dict(weight=str(t),source=s,coefficients=c.tolist(),rhs=b)
                                 for t,s,c,b in zip(x,S,C,B)if t],loads=[str(t)for t in loads]))
with Path('FMM-A977-weighted-hybrid-certificates-'+a.tag+'.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),sum(x['closed']for x in out),flush=True)
