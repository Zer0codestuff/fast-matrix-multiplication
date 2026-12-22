from collections import defaultdict, Counter
import json

# Independent direct transcription of the ten products and six readouts
# in Boyer--Dumas's author poster after common pole clearing by epsilon.
# Index as (row,column,epsilon_degree,integer_coefficient).
A = [
    [(0,0,0,1)],
    [(0,0,0,1),(1,1,0,1)],
    [(1,1,0,1)],
    [(2,1,0,1),(2,0,1,1)],
    [(1,1,0,1),(0,1,1,1)],
    [(0,0,0,1),(0,1,1,1)],
    [(1,0,0,1),(2,1,0,1)],
    [(1,0,0,1)],
    [(2,1,0,1)],
    [(1,0,0,1),(2,0,1,1)],
]
B = [
    [(1,1,0,1)],
    [(1,1,0,1),(0,0,1,1)],
    [(1,0,0,1),(1,1,0,1)],
    [(0,0,0,1),(1,0,1,1)],
    [(1,0,0,1),(0,0,1,-1)],
    [(1,1,0,1),(0,1,1,1)],
    [(0,0,0,1),(1,1,1,1)],
    [(0,0,0,1),(0,1,0,1)],
    [(0,0,0,1)],
    [(0,1,0,1),(1,1,1,-1)],
]
W = {
    (0,0):[(1,0,1),(2,0,-1),(4,0,1),(0,0,-1)],
    (0,1):[(5,0,1),(0,0,-1)],
    (1,0):[(4,1,1),(3,1,-1),(6,1,1)],
    (1,1):[(1,1,1),(5,1,-1),(9,1,1)],
    (2,0):[(3,0,1),(8,0,-1)],
    (2,1):[(6,0,1),(7,0,-1),(9,0,1),(8,0,-1)],
}
arr=defaultdict(int)
for w, read in W.items():
    for t,d,c in read:
      for i,j,da,a in A[t]:
        for k,l,db,b in B[t]:
          arr[(d+da+db,(i,j),(k,l),w)] += c*a*b
arr={key:v for key,v in arr.items() if v}
target={(1,(i,k),(k,j),(i,j)):1
        for i in range(3) for k in range(2) for j in range(2)}
assert {key:v for key,v in arr.items() if key[0]<=1}==target
summary=Counter(key[0] for key in arr)
assert 1000**5<12**14 and 2**14<7**5
print(json.dumps({'degrees_nonzero':dict(summary),'leading_exact':True,
 'integer_product_count':10,'no_bad_polar_term':True,
 'elementary_exponent_inequalities':True,
 'source':'Boyer--Dumas poster p14_BoDu.pdf, explicit right column'},indent=2))
