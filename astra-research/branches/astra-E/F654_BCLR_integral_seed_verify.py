# Boyer–Dumas primary author poster, p14_BoDu.pdf, formulas S_i,T_i,P_i.
from collections import defaultdict
from itertools import product
import json

def f(*p):return {(x,k):a for x,k,a in p}
def plus(f,g):
    s=dict(f)
    for k,v in g.items():s[k]=s.get(k,0)+v
    return {k:x for k,x in s.items() if x}
def e(x):return f((x,0,1))
def t(x,a=1):return f((x,1,a))
A11,A12,A21,A22,A31,A32='11','12','21','22','31','32'
B11,B12,B21,B22='11','12','21','22'
U=[e(A11),plus(e(A11),e(A22)),e(A22),plus(e(A32),t(A31)),plus(e(A22),t(A12)),plus(e(A11),t(A12)),plus(e(A21),e(A32)),e(A21),e(A32),plus(e(A21),t(A31))]
V=[e(B22),plus(e(B22),t(B11)),plus(e(B21),e(B22)),plus(e(B11),t(B21)),plus(e(B21),t(B11,-1)),plus(e(B22),t(B12)),plus(e(B11),t(B22)),plus(e(B11),e(B12)),e(B11),plus(e(B12),t(B22,-1))]
W={0:[('11',0,-1),('12',0,-1)],1:[('11',0,1),('22',1,1)],2:[('11',0,-1)],
 3:[('21',1,-1),('31',0,1)],4:[('11',0,1),('21',1,1)],5:[('12',0,1),('22',1,-1)],
 6:[('21',1,1),('32',0,1)],7:[('32',0,-1)],8:[('31',0,-1),('32',0,-1)],9:[('22',1,1),('32',0,1)]}
Z=defaultdict(int)
for r in range(10):
    for (a,i),u in U[r].items():
        for (b,j),v in V[r].items():
            for c,k,w in W[r]:Z[(a,b,c,i+j+k)]+=u*v*w
ref={(i+j,j+k,i+k,1) for i in '123' for j,k in product('12',repeat=2)}
assert all(v==(c in ref) for c,v in Z.items() if c[-1]<2)
assert all(Z[x]==1 for x in ref)
q=1000
print(json.dumps(dict(nonzero_degree1=len(ref),terms=10,degree0=0,
                      nonzero_degrees={d:sum(v!=0 and c[-1]==d for c,v in Z.items()) for d in range(4)},
                      square_cyclic_side=12,square_cyclic_border_terms=q,unit_coefficient=True,entry_ring='Z'),indent=2,sort_keys=True))
