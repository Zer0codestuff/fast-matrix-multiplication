"""A1175: verify 12 disjoint demands over the physical 165 coordinates.
No block coordinates from the optimizer A1174 enter this replay."""
import json,math
from pathlib import Path
import sympy as sp
from flint import fmpz_mat
F=json.load(open('FMM-A1173-complete-rational-segre-family-arrangement.json'))
B=json.load(open('FMM-A1163-merged-saturated-segre-bank-1.json'))
def dy(u,v):return [a*b for a in u for b in v]
def qmat(M):return sp.Matrix(M).applyfunc(sp.Rational)
def prim(v):
    D=math.lcm(*(int(x.q)for x in v));return [int(D*x)for x in v]
def rank(C):return fmpz_mat(C).rank()
L=[[dy(u,v)if k==0 else dy(v,u)for v in V]for k,u,V in F['families']]
L += [[dy(u,v)]for u,v in F['isolated']]
X=qmat(B['bank_coordinates']);Y=qmat(B['target_coordinates'])
J=list(X.rref()[1]);C=X[:,J].inv()*Y
R=[dy(*B['bank'][j])for j in J]
T=[prim((sp.Matrix(R).T*C)[:,k])for k in range(C.cols)]
assert rank(T)==13
groups=[[i]for i in range(10,18)]+[[1,6,8],[0,7,9],[3,4,5],[2]]
assert sorted(sum(groups,[]))==list(range(len(L)))
assert rank(sum(L,[]))==rank(T+sum(L,[]))==23
rows=[]
for J in groups:
    D=sum([V for j,V in enumerate(L)if j not in J],[])
    a,b=rank(D),rank(D+T)
    rows.append(dict(families=J,complement_rank=a,with_target=b,demand=b-a))
expected=[1]*8+[4,4,4,1]
assert [s['demand']for s in rows]==expected
outs=dict(rank=L and 23,slice_rank=13,partition_cuts=rows,bound=sum(expected),complete_arrangement='A1173')
with Path('FMM-A1175-independent-disjoint-segre-family-cut-certificate.json').open('x')as file:
    json.dump(outs,file,indent=2);file.write('\n')
print(outs,flush=True)
