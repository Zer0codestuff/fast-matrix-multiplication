"""Finite presentation of affine-in-m ledgers in F555; both affine slope and base
are checked. Geometry and rank deductions are in the companion note."""
# f(m)=(slope,offset). A strict positive gap at m=8 and positive slope proves it for all m>=8.
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sub(x,y):return tuple(a-b for a,b in zip(x,y))
def mul(n,x):return tuple(n*a for a in x)
def ev(x,m):return x[0]*m+x[1]
m=(1,0);r=(2,4);R=(8,4)
cuts={
 "partial 6x(m-5)":((4,-21),(1,2)),
 "extended nonsingular":((5,-10),(1,-1)),
 "extended outside group":((5,-9),(1,1)),
 "4D square":((3,-6),(1,1)),
 "3D common eigenspace":((2,-4),(1,2)),
 "full group code":((1,-1),(1,-2)),
 "virtual node":((2,-4),(1,1)),
 "balanced saturated q2":((9,0),R),
 "fixed-ray fibre two":((10,-6),R),
 "rank-one conic count":((5,-6),(0,32)),
}
for name,(lo,up)in cuts.items():
    gap=sub(lo,up)
    assert gap[0]>=0 and ev(gap,8)>0
    print(name, "gap",gap,"at 8",ev(gap,8))
group_cases=[(6,-5,4),(6,-4,5),(6,-5,4),(4,-2,3),(3,-1,3),(4,-3,2)]
for a,b0,g0 in group_cases:
    b=(1,b0)
    threshold=add(b,(0,a+1))
    gmin=(1,g0)
    assert sub(gmin,threshold)[0]==0 and ev(sub(gmin,threshold),8)>=0
p=(1,6)
A=sub(add((0,6),mul(5,m)),p)
Sdeg=sub(m,mul(5,m))
Tdeg=add(sub(m,(0,6)),sub(add(sub(r,m),mul(5,m)),A))
assert A==(4,0) and Sdeg==(-4,0) and Tdeg==(3,-2)
det=sub(Tdeg,Sdeg)
assert det==(7,-2) and sub(R,det)==p and sub(mul(6,m),p)==(5,-6)
s=(0,6);n=(1,-1)
assert sub(sub(p,n),s)==(0,1)
print("polar degree",det,"exclusivity",sub(R,det),"rank-two budget",sub(mul(6,m),p))
# q is bounded already by the generic extended Yang inequalities.
for rho in (5,6):
    qmax=max(q for q in range(10)if q<=5 and 5*max(0,rho-q)+max(0,6-q)<=40-8*q)
    assert qmax=={5:4,6:2}[rho]
    print("rho",rho,"max q",qmax)
assert add(mul(5,m),(0,14))==add((0,4),mul(5,sub(r,add(m,(0,2)))))
