#!/usr/bin/env python3
"""Exact Q(sqrt6) flags, small tensor rank prerequisites, residual determinant support."""
from fractions import Fraction as Q
from itertools import product, permutations
from pathlib import Path
import json
p=Path(__file__).parent
D=(1,4,8)
R=[7,6,6,4,6,4,4,2]
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def mul(x,y):return (x[0]*y[0]+6*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def nn(x):
    a,b=x
    if a>=0 and b>=0:return True
    if a<0 and b<=0:return False
    if a>=0:return a*a>=6*b*b
    return 6*b*b>=a*a
w0=(Q(1),Q(0));w1=(Q(0),Q(1,3))
w2=(Q(2,5),Q(1,15));w3=(Q(4,5),Q(-1,5))
w=[(w0,w1,w2,w3)[q.bit_count()] for q in range(8)]
lam=(Q(4),Q(1))
strict={}
for q in range(8):
    flags=[f for f in range(8) if not f&q]
    budgets=[([i for i,f in enumerate(flags) if not f&t],R[q|t]) for t in flags]
    ans=[];target=mul(lam,w[q])
    def rec(acc,cost):
        i=len(acc)
        if any(sum(acc[j] if j<i else R[q] for j in js)<lb for js,lb in budgets):return
        if i==len(flags):
            ans.append(tuple(acc));return
        for n in range(R[q]+1):
            s=add(cost,mul((Q(n),Q(0)),w[flags[i]]))
            if nn(sub(s,target)):break
            rec(acc+[n],s)
    rec([],(Q(0),Q(0)))
    z=[{str(f):n for f,n in zip(flags,v) if n} for v in ans]
    strict[q]=z
    assert all(max(v)<R[q] for v in ans)
    if q==0:
        assert len(ans)==4 and all(sum(v)==7 and any(n and f.bit_count()>1 for f,n in zip(flags,v)) for v in ans)
    elif q.bit_count()==1:
        assert set(ans)=={(4,0,0,2),(3,1,1,1)}
    else: assert not ans

atlas=json.loads((p/'F588_ALL_STRASSEN_GL2_SUPPORTS.json').read_text())
for temp,_ in atlas['patterns']:
    for row in temp:assert sum(D[i]==row[i] for i in range(3))<=1

def sparse_terms(q):
    ans=[]
    for i,k,j in product(range(2),repeat=3):
        v=(2*i+k,2*k+j,2*j+i)
        if all(not(q>>(2-h)&1 and D[h]>>v[h]&1) for h in range(3)):ans.append(v)
    return ans
# For each double-mask projection tensor, test a 3x3 contraction determinant vanishes identically.
singular_modes={}
for q in (3,5,6):
    T=sparse_terms(q);S=[sorted({x[h] for x in T}) for h in range(3)]
    assert len(T)==4 and all(len(s)==3 for s in S)
    bad=[]
    for m in range(3):
        a,b=((m+1)%3,(m+2)%3)
        E={(x[a],x[b]):x[m] for x in T}
        assert len(E)==len(T)
        det={}
        for perm in permutations(range(3)):
            keys=[(S[a][i],S[b][j]) for i,j in enumerate(perm)]
            if not all(k in E for k in keys):continue
            mon=tuple(sorted(E[k] for k in keys))
            sign=(-1)**sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])
            det[mon]=det.get(mon,0)+sign
        if not any(det.values()):bad.append(m)
    assert bad
    singular_modes[q]=bad
assert len(sparse_terms(7))==2
assert all(len({x[h] for x in sparse_terms(7)})==2 for h in range(3))

# Residual determinant: each nonzero permutation product contains factors y and z;
# at y=z=0 the top-left 2x2 diagonal contributes x^2.
supports=[[{'x','y'},{'x','y','z'},{'y'}],
          [set(),{'x','z'},{'y'}],
          [{'z'},{'z'},set()]]
for perm in permutations(range(3)):
    for digits in product(*(supports[i][j] for i,j in enumerate(perm))):
        assert 'y' in digits and 'z' in digits
assert supports[0][0]&{'x'}==supports[1][1]&{'x'}=={'x'}
assert supports[1][0]==set()
print(json.dumps({'strict_histograms_by_state':strict,
                  'atlas_support_templates_checked':len(atlas['patterns']),
                  'double_marked_tensor_identically_singular_slice_modes':singular_modes,
                  'strict_weight_boundary':'4+sqrt(6)'},indent=2))
