from itertools import product
import json

def cap(a,b,c):
    rhs=(a*a//4)*(b*b//4)*(c*c//4)
    B=max(a,b,c)+1
    def ok(u):
        return (u-a-1)*(u-b-1)*(u-c-1)<=rhs
    lo,hi=B,B+1
    while ok(hi):
        hi=B+2*(hi-B)
    while lo+1<hi:
        mid=(lo+hi)//2
        if ok(mid): lo=mid
        else: hi=mid
    return lo

structural=examples=positions=0
for a,b,c in product(range(1,16), repeat=3):
    r=cap(a,b,c)
    for x,y,z in product(range(1,a+1),range(1,b+1),range(1,c+1)):
        g=min(x+y+x*(b-y),y+z+y*(c-z),z+x+z*(a-x))
        assert g<=r
        structural+=1
    if a==b==c: assert r==a+1+a*a//4

for n in range(2,19):
    q=n//2
    reps=[(i,j+q) for i in range(q) for j in range(q)]
    assert len(reps)==len(set(reps))==q*q
    for lhs,rhs in product(reps,repeat=2):
        assert lhs[1]!=rhs[0] # all three adjacent products, including either label order
        positions+=3*n*n
    examples+=1

def lower(a,b,c): return a*b+b*c+c*a-(a+b+c)-cap(a,b,c)
def paired(n): return 3*n*n-2*n-n*((n-1)//2)-((n-1)%2)
rows={n:[lower(n,n,n),paired(n),max(lower(n,n,n),paired(n))] for n in
      (2,3,4,5,6,7,8,11,12,16,20,21,22,24,32,64,152,1024)}
rects={str((a,b,c)):lower(a,b,c) for a,b,c in
       ((32,4,32),(32,8,32),(64,16,64),(64,32,64),(64,48,64),(64,64,64))}
assert rows[152][0]==62927
print(json.dumps(dict(dimension_assignments=structural,explicit_cyclic_examples=examples,
    exact_ordered_matrix_positions=positions,square_cyclic_paired_max=rows,
    rectangular_cyclic=rects),indent=2,sort_keys=True))
