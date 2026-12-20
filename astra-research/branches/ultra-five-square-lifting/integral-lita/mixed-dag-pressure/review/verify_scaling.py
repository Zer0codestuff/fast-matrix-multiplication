"""Finite exact cross sections and outward reversed-walk truncation bounds."""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
import json
from intervals import I, add, sub, mul, inv, log_bounds, pow_bounds

@lru_cache(None)
def cost(a,b):
    if b<a:return cost(b,a)
    s=min(a,b//3)
    v=7**s * 2**(a+b-3*s)
    if a>=3:v=min(v,14*(cost(a-3,b-2)+cost(a-2,b-3)))
    return v

def reversed_words(R,J):
    # Starting at current difference d, both next differences d±1
    # occur equally. Count valid suffixes, not their probabilities.
    z=(R+5*J)//10
    v={d:1 for d in range(-z,z+1)}
    for j in range(J-1,-1,-1):
        z=(R+5*j)//10
        v={d:v.get(d-1,0)+v.get(d+1,0) for d in range(-z,z+1)}
    return v

for R in (15,20,31):
    J=8
    for d,count in reversed_words(R,J).items():
        brute=0
        for walk in product((-1,1),repeat=J):
            y=d
            for j,move in enumerate(walk,1):
                y-=move
                if 10*abs(y)>R+5*j:break
            else:brute+=1
        assert brute==count

D=sub(I(3),mul(log_bounds(7),inv(log_bounds(2))))
alpha=sub(I(1),mul(I(Q(1,5)),D))
J=384
# At fair tilt, using exp parameter ln(2):
# E 2^xi=5/4, expansion 5 beta=1/2, so the ratio <9/10.
assert Q(25,32)<Q(81,100)
tail=20*Q(9,10)**(J+1)
rows=[]
for R in (20,40,80,81,82,83,84,160,320,640):
    fare=pow_bounds(2,mul(I(R),alpha))
    walks=reversed_words(R,J)
    low=high=Q(0)
    for d,num in walks.items():
        if (R+d)%2:continue
        c=cost((R+d)//2,(R-d)//2)
        h=Q(num,2**J)
        low+=c*h
        high+=c*min(Q(1),h+tail)
    enclosure=low/fare[1],high/fare[0]
    assert 0<enclosure[0]<=enclosure[1]
    rows.append({"R":R,"residue":R%5,"display":list(map(float,enclosure)),
                 "lower":str(enclosure[0]),"upper":str(enclosure[1])})
print(json.dumps({"r":"0","j":J,"tail":str(tail),"exact_word_crosschecks":3,
                  "note":"K_(nu,R)(0) divided by 2 sqrt(5)/sqrt(2 pi)",
                  "rows":rows},sort_keys=True))
