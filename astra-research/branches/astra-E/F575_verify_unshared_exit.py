from fractions import Fraction as Q
from itertools import product
import contextlib,io,json
# Reuse coefficient conventions; verify this fixture independently of prior recurrence.
with contextlib.redirect_stdout(io.StringIO()):
    from F573_verify_cyclic_mixed_scc import STRASSEN,CLASSICAL,check_tensor
old=CLASSICAL[0]
half=tuple(Q(c,2) for c in old[2])
nine=[(old[0],old[1],half)]*2+CLASSICAL[1:]
assert len(nine)==9 and all(any(a) and any(b) and any(c) for a,b,c in nine)
check_tensor(nine); check_tensor(STRASSEN)
def calc(shared,depth):
    a=b=1
    trace=[]
    for d in range(1,depth+1):
        a,b=min(7**d if shared else 8**d,8*a+b),min(7**d,a+6*b)
        assert a==(7**d if shared else 8**d)
        assert b==7**d
        trace.append((a,b))
    return trace[-1]
print(json.dumps({'Brent_eq':128,'depth':26,'true_unshared':calc(False,26),
                  'false_commonized_model':calc(True,26)},indent=2))
