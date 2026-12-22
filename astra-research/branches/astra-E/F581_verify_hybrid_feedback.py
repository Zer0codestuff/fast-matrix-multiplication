from math import log2
from fractions import Fraction as Q
import contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
    from F573_verify_cyclic_mixed_scc import STRASSEN,CLASSICAL,check_tensor
for terms in (STRASSEN,CLASSICAL):check_tensor(terms)

def eval_model(outerA,outerB,kmax=4096):
    a=[1];b=[1]
    for d in range(1,kmax+1):
        h=d-1;k=h//2;leaf=h-k
        a.append(min(8**d,6*a[h]+outerA**k*b[leaf]) if outerA else 8**d)
        b.append(min(8**d,6*b[h]+outerB**k*a[leaf]) if outerB else 8**d)
    return a,b

for case,out in [((7,7),7),((0,0),8)]:
    ar,br=eval_model(*case)
    assert all(x==y==out**i for i,(x,y) in enumerate(zip(ar,br)))
w=log2(7)
descs=[((7,7),(w,w)),((7,8),((2*w+3)/3,(w+6)/3)),((7,0),((w+3)/2,3))]
ans=[]
for pair,exact in descs:
    ar,br=eval_model(*pair)
    got=[]
    for d in (16,32,64,128,256,512,1024,4096):
        got.append((d,log2(ar[d])/d,log2(br[d])/d))
    assert max(abs(p-q) for p,q in zip(got[-1][1:],exact))<0.003
    ans.append({'outer_slot_ranks_A_B':pair,'proof_limit':exact,'finite_exact_cost_log_check':got})
# For mixed 7/8: cubed bases make the exact threshold feedback identity visible.
a3=7*7*8;b3=7*8*8
assert Q(a3**2,7**3)==b3 and Q(b3**2,8**3)==a3
print(json.dumps({'Brent_eq':128,'fixtures':ans},indent=2))
