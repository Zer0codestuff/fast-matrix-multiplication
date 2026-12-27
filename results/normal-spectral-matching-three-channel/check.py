"""Direct endpoint check using original rotation entries, no reduced pencil.
Python 3.9+. Run in directory with points.txt. Optional argument = worker count.
"""
import sys, math, time
from pathlib import Path
from multiprocessing import Pool
D=10**10
H=10**12
a=482659758755
l=109894297538
ha=(a,l,3*a-958000000000)
hb=(-a,-l,3*a)
n=2048
def need(v):
    if not v: raise ArithmeticError
def ceil(x,y): return -(-x//y)
def node(idx,z1,z2,u1,u2,t0,t1,loss,h):
    # dbar=1000*d. Complex entries below are pairs real + i*dbar*imag.
    s=1000-3*h
    dd=1000**2-s*s
    x,y,u,v=[int(w)*(1-h) for w in (z1,z2,u1,u2)]
    tau=t0+h*(t1-t0)
    c=D*D+x*x+y*y
    dc=2*(x*u+y*v)
    L=((c-2*x*x,-2*x*y,2*D*x),(-2*x*y,c-2*y*y,2*D*y),(-2*D*x,-2*D*y,2*D*D-c))
    dl=((dc-4*x*u,-2*(x*v+y*u),2*D*u),(-2*(x*v+y*u),dc-4*y*v,2*D*v),(-2*D*u,-2*D*v,-dc))
    r=n*n+idx*idx
    C=n*n-idx*idx
    S=2*n*idx
    # V numerator divided by 1000*r. Differentiate V wrt f before substituting.
    re=[]; im=[]
    for i in range(3):
        p,q,k=L[i]
        j,o,b=dl[i]
        R=(s*C*p+1000*S*q,-1000*S*p+s*C*q,1000*r*k)
        I=(C*q,C*p,0)
        Rx=(s*C*j+1000*S*o,-1000*S*j+s*C*o,1000*r*b)
        Ix=(C*o,C*j,0)
        Rf=(-s*S*p+1000*C*q,-1000*C*p-s*S*q,0)
        If=(-S*q,-S*p,0)
        # E = (LV)_x + tau ((LV)HA - HB(LV)), no multiplication by U*.
        for R0,X0,F0,T in ((R,Rx,Rf,re),(I,Ix,If,im)):
            T.append([(r*(c*X0[k]-dc*R0[k])+2*n*n*c*F0[k])*H*D+
                      r*c*R0[k]*tau*(ha[k]-hb[i]) for k in range(3)])
    rad=1000*r*r*c*c*H*(tau-loss)
    # use row Gram rather than column Gram
    def gram(i,j):
        real=rad*rad if i==j else 0
        imag=0
        for w in range(3):
            real-=re[i][w]*re[j][w]+dd*im[i][w]*im[j][w]
            imag+=re[i][w]*im[j][w]-im[i][w]*re[j][w]
        return real,imag
    x,y,z=(gram(i,i)[0] for i in range(3))
    (p,q),(r,s),(t,u)=(gram(i,j) for i,j in [(0,1),(1,2),(2,0)])
    # elementary symmetric polynomials of three real Gram eigenvalues
    A=p*p+dd*q*q;B=r*r+dd*s*s;C=t*t+dd*u*u
    return x+y+z,x*y+y*z+z*x-A-B-C,x*y*z-z*A-x*B-y*C+2*(p*r*t-dd*(q*s*t+p*s*u+q*r*u))
def matrix(m):
    # polynomial m! p(t) from forward differences with falling factorials
    from math import comb,factorial
    A=[[0]*(m+1) for _ in range(m+1)]
    poly=[1]
    for k in range(m+1):
        for i in range(k+1):
            weight=(-1)**(k-i)*comb(k,i)*factorial(m)//factorial(k)
            for j,b in enumerate(poly): A[j][i]+=weight*b
        poly=[a-k*b for a,b in zip([0]+poly,poly+[0])]
    return A
tables=[matrix(m) for m in (12,24,36)]
def prove(c,level=0):
    # exact enclosure via interval Horner on [0,1], bisect if insufficient
    lo=0
    for a in reversed(c):lo=a+min(lo,0)
    if lo>0:return level
    if min(c[0],sum(c))<=0 or level>=18:raise ValueError('positivity failed')
    m=len(c)-1
    l=[a<<(m-j) for j,a in enumerate(c)]
    r=l.copy()
    for i in range(m):
        for j in range(m-1,i-1,-1):r[j]+=r[j+1]
    return max(prove(l,level+1),prove(r,level+1))
def check(arg):
    j,row=arg
    x,y,p,q,t,u,v,w=row
    dx=(p-x)*n;dy=(q-y)*n
    need(25*(dx*dx+dy*dy)<=D*D and min(t,u,v,w)>D//2 and max(t,u,v,w)<12*D)
    slope=ceil(n*max(abs(t-u),abs(v-w)),D)
    charge=ceil((80+6*slope)*D,8*n*n)
    depths=[]
    for k,(X,Y,T,V) in enumerate(((x,y,t,v),(p,q,u,w))):
        loss=charge
        need(min(T,V)>loss)
        seq=[node(j+k,X,Y,dx,dy,T,V,loss,h) for h in range(38)]
        for tab,values in zip(tables,zip(*seq)):
            m=len(tab)-1
            c=[sum(a*b for a,b in zip(r,values)) for r in tab]
            need(sum(a*37**i for i,a in enumerate(c))==values[37]*math.factorial(m))
            try:depths.append(prove(c))
            except ValueError:raise ValueError((j,k,m))
    return max(depths)
if __name__=='__main__':
    data=[list(map(int,r.split())) for r in Path('points.txt').read_text().splitlines()]
    need(data.pop(0)==[2048,958000] and len(data)==n)
    need(data[0][1]==data[-1][3]==0 and all(x[2:4]==y[:2] for x,y in zip(data,data[1:])))
    need(all(25*(r[i]**2+r[i+1]**2)<=D*D for r in data for i in (0,2)))
    need(sum(r[4]+r[5] for r in data)==sum(r[6]+r[7] for r in data)==169324952979644)
    print('PASS input, endpoints, exact clock totals',flush=True)
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 3) as pool:
        d=list(pool.imap(check,enumerate(data),chunksize=8))
    print('PASS raw LV derivative, row Gram, trace, e2 and determinant, interval Horner')
    print('cells',len(d),'polynomials',6*len(d),'max depth',max(d),'extra polynomial evaluations',6*len(d))
