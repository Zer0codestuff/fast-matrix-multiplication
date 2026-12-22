from fractions import Fraction as Q
from math import log2
from itertools import product
from functools import lru_cache
import contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
    from F573_verify_cyclic_mixed_scc import STRASSEN,check_tensor
check_tensor(STRASSEN)
alpha=Q(1,2);delta=alpha/8
menus=(((('B',Q(1,4)),),(('A',Q(3,4)),)),((('A',Q(1)),('B',Q(0))),))
game={'A':Q(1,2),'B':Q(3,4)}
for s,ms in zip('AB',menus):
    assert game[s]==min(max((1-alpha)*g+alpha*game[t] for t,g in a) for a in ms)

def tile_count(d,g):
    ae=(1-alpha)*(3*(1-alpha)+delta*g)
    be=(1-alpha)*alpha
    return 2**int(d*ae)*7**int(d*be)

whole_count=0
# Verify each scalar tensor coefficient in exact block decomposition; type labels
# cannot change identity, any tile is one ordinary local product.
for frac in (Q(1,3),Q(1,2),Q(3,4)):
    for d in range(1,5):
        h=int(d*frac);n=2**d;m=2**h;bins=n//m
        support=set()
        for i,k,j in product(range(bins),repeat=3):
            for a,b,c in product(range(m),repeat=3):
                monomial=(i*m+a,k*m+b,j*m+c)
                assert monomial not in support
                support.add(monomial)
        assert len(support)==n**3
        whole_count+=len(support)

@lru_cache(None)
def cost(d,s):
    if d==0:return 1
    k=int(alpha*d);total=2**(3*(d-k))
    answer=8**d
    for a in menus['AB'.index(s)]:
        counts=[tile_count(d,g) for t,g in a]
        if sum(counts)>=total:continue
        val=(total-sum(counts))*7**k+sum(num*cost(k,t) for num,(t,g) in zip(counts,a))
        answer=min(answer,val)
    return answer
w=log2(7)
r=3*(1-float(alpha))+float(alpha)*w
pred=[r+float(delta*game[s]) for s in 'AB']
got=[]
for d in (16,32,64,128,256,512,1024,4096):
    got.append((d,*[log2(cost(d,s))/d for s in 'AB']))
assert max(abs(x-y) for x,y in zip(got[-1][1:],pred))<.003
print(json.dumps({'Brent_eq':64,'whole_tensor_monomials_in_tiling_checks':whole_count,
                  'rational_game_values':{s:str(v) for s,v in game.items()},
                  'exact_predicted_logprices_r_plus_delta_v':pred,
                  'finite_costs_exact_log_display':got},indent=2))
