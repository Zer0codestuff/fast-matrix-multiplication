from fractions import Fraction as Q
from itertools import product
from collections import Counter
import json
C=Counter()
def test(key,x):
    assert x,key
    C[key]+=1
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(a,s): return tuple(x*s for x in a)
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a): return (a[0],-a[1])
def mag(a): return dot(a,a)
for t,d in product(range(-4,5),range(1,4)):
    h=Q(t,d); n=((1-h*h)/(1+h*h),2*h/(1+h*h))
    assert mag(n)==1
    for q,a in [(Q(1),Q(1)),(Q(1),Q(3,4)),(Q(3),Q(2)),(Q(2),Q(1,2)),(Q(5),Q(1,5)),(Q(4),Q(7,2))]:
        F=(q*q-a*a)/2; k=2*F/(q*q)
        test('pressure_gradient_distance',(q-a)**2<=2*F)
        for x,y,z in product(range(-2,3),repeat=3):
            f=x+z
            if f<0: continue
            H=((Q(x),Q(y)),(Q(y),Q(z)))
            gradq=tuple(dot(row,n) for row in H)
            grada=scale(sub(gradq,scale(n,f)),q/a)
            Dn=tuple(tuple((H[i][j]-n[i]*gradq[j])/q for j in range(2)) for i in range(2))
            DG=tuple(tuple(n[i]*grada[j]+a*Dn[i][j] for j in range(2)) for i in range(2))
            div=DG[0][0]+DG[1][1]; curl=DG[1][0]-DG[0][1]
            test('literal_divergence',div==k*dot(n,grada))
            test('literal_curl',curl==k*(grada[0]*n[1]-grada[1]*n[0]))
            Gb=(div/2,-curl/2)
            Gz=((DG[0][0]-DG[1][1])/2,(-DG[1][0]-DG[0][1])/2)
            nc=conj(n)
            test('exact_complex_RHS',Gb==scale(mul(nc,grada),k/2))
            test('exact_conjugated_Beltrami',scale(Gb,1-k/2)==scale(mul(mul(nc,nc),conj(Gz)),k/2))
            J=mag(Gz)-mag(Gb)
            test('literal_oriented_Jacobian',J==DG[0][1]*DG[1][0]-DG[0][0]*DG[1][1])
            test('Jacobian_nonnegative',J>=0)
            E=sum(dot(row,row) for row in DG)
            test('literal_energy',E==2*(mag(Gz)+mag(Gb)))
            if k<=Q(1,2): test('uniform_nondegenerate_energy',E<=3*J)
# A C1 polynomial instance of the radial cutoff; C∞ in proof is equally available.
for i in range(1,1201):
    r=Q(i,200)
    if r<=1: f=I=Q(0)
    elif r<2:
        t=r-1; f=3*t*t-2*t**3
        I=t**3+t**4/4-2*t**5/5
        Ip=3*t*t+t**3-2*t**4
        test('radial_integral_derivative',Ip==r*f)
    else:
        f=Q(1); I=Q(17,20)+(r*r-4)/2
    test('cutoff_bounds',0<=f<=1 and I>=0)
    if f:
        B=I/(r*r); Bp=f/r-2*I/(r**3)
        test('literal_one_form_exterior_derivative',2*B+r*Bp==f)
        test('cutoff_energy_ratio',(I/r)**2/f<=(r-1)**2*f)
    else: test('vanishing_cutoff',I==0)
for r1,r2 in product([Q(1,2),Q(2,3),Q(3,4),Q(8,9),Q(1)],repeat=2):
    for v1,v2 in product([Q(i,j) for i in range(1,6) for j in range(1,3)],repeat=2):
        for N in range(2,6):
            w=(v1*v1-v2*v2)/2; rho=r1-r2
            a=2*(N-1)/(r2*(v1+v2)); b=(N-1)*v1/(r1*r2); c=2/(v1*v2*(v1+v2))
            test('two_radius_energy_difference',(N-1)*(v2/r2-v1/r1)==-a*w+b*rho)
            test('inverse_radius_difference',1/v1-1/v2==-c*w)
            test('positive_radial_coefficients',min(a,b,c)>0)
for S,T,V in product(range(1,41),repeat=3):
    if S<=T and S<=V:
        test('ordinary_Volterra_kernel_bound',Q(S,V**3)<=Q(1,S*V))
        test('weighted_Volterra_kernel_bound',Q(S,T*T*V)<=Q(1,S*V))
for widths in product(range(1,6),repeat=6):
    b=[Q(w,2**i) for i,w in enumerate(widths)]
    for m in range(6):
        if b[m]!=max(b[m:]): continue
        H=sum(Q(widths[l],8**l) for l in range(m,6))
        bound=Q(4*widths[m],3*8**m)
        test('literal_record_tail',H<=bound)
        N=2**((m+1)//2); W=Q(widths[m],N); vm=Q(2**m)
        test('record_width_scale',H/(W/vm)<=Q(4*N,3*4**m))
for X,L,R in product([Q(i,12) for i in range(1,13)],repeat=3):
    if not 0<L<X<=R: continue
    K=R*R-X*X; Xref=2*L-X; y2=K+Xref*Xref
    test('literal_reflection_gap',R*R-y2==4*L*(X-L))
print(json.dumps({'counts':dict(sorted(C.items())),'total':sum(C.values()),'scope':'exact rational scalar identities; continuous proof in README'},sort_keys=True,indent=2))
