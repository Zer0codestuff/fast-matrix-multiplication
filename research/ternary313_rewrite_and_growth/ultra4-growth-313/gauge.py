"""Globally bound the continuous diagonal-isotropy minimum for fixed exact FMM factors.
Floating Newton iterates are optional discovery only. Rational gauges, coefficients,
gradient and global Hessian lower bounds constitute the certificate.
"""
from collections import Counter
from fractions import Fraction as Q
import math
from mix import loadcert,P,Path,json,sys
DIMS=(7,7,9);DIM=20
def coord(k,i):return None if i==0 else (0,6,12)[k]+i-1
def support(t):return [(divmod(a,n),abs(v)) for a,v in enumerate(t[0]) if v for n in [t[1]]]
def forms(T):
    C=Counter()
    for u,v,w in zip(*T):
        U=support((u,7));V=support((v,9));W=support((w,7))
        for (i,j),a in U:
          for (j0,k),b in V:
            for (k0,i0),c in W:
                alpha=[]
                for l,f,g in ((0,i,i0),(1,j0,j),(2,k0,k)):
                    if f==g:continue
                    if f:alpha.append((coord(l,f),1))
                    if g:alpha.append((coord(l,g),-1))
                C[tuple(sorted(alpha))]+=a*b*c
    return C
def real_run(C):
    def fg(x,hessian):
        F=0.;g=[0.]*DIM;H=[[0.]*DIM for _ in range(DIM)]
        for a,w in C.items():
            f=w*math.exp(sum(x[i]*s for i,s in a));F+=f
            for i,s in a:
                g[i]+=s*f
                if hessian:
                    for j,t in a:H[i][j]+=s*t*f
        return F,g,H
    x=[0.]*DIM
    for _ in range(16):
        F,g,H=fg(x,True)
        if max(map(abs,g))<1e-8:break
        A=[r+[v] for r,v in zip(H,g)]
        for i in range(DIM):
            best=max(range(i,DIM),key=lambda j:abs(A[j][i]));A[i],A[best]=A[best],A[i]
            p=A[i][i];assert abs(p)>1e-10
            A[i]=[a/p for a in A[i]]
            for j in range(DIM):
                if j==i:continue
                q=A[j][i];A[j]=[a-q*b for a,b in zip(A[j],A[i])]
        d=[r[-1] for r in A];step=1
        while step>0.00001:
            y=[a-step*b for a,b in zip(x,d)];f=fg(y,False)[0]
            if f<=F+1e-8:x=y;break
            step/=2
    return [Q(round(math.exp(a)*65536),65536) for a in x]
def qr(q):return [q.numerator,q.denominator]
def verify(T,C,x):
    g=[Q(0)]*DIM;F=Q(0)
    for a,c in C.items():
        w=Q(c)
        for i,s in a:w=w*x[i] if s==1 else w/x[i]
        F+=w
        for i,s in a:g[i]+=s*w
    # Uniform Hessian diagonal guarantee from the pair of pure monomials ±e_i.
    curvature=[2*math.isqrt(C[((i,1),)]*C[((i,-1),)]) for i in range(DIM)]
    assert min(curvature)>0,curvature
    lo=F-sum(t*t/(2*m) for t,m in zip(g,curvature))
    # Independent factor-norm evaluation of the same mass.
    scal=[[Q(1)]+[x[coord(k,i)] for i in range(1,n)] for k,n in enumerate(DIMS)]
    L=[];E=[Q(0)]*63
    for u,v,w in zip(*T):
        U=sum(t*scal[0][i]/scal[1][j] for (i,j),t in support((u,7)))
        V=sum(t*scal[1][j]/scal[2][k] for (j,k),t in support((v,9)))
        W=[Q(0)]*63
        for (k,i),t in support((w,7)):W[7*k+i]=t*scal[2][k]/scal[0][i]
        Z=[U*V*t for t in W];L.append(max(Z));E=[a+b for a,b in zip(E,Z)]
    assert F==sum(E) and max(L)<lo/63
    return {'distinct_monomials':len(C),'unscaled_mass':sum(C.values()),'coordinate_curvatures':curvature,'exact_gradient':[qr(z) for z in g],
            'certified_mass_lower':qr(lo),'witness_mass_upper':qr(F),'witness_max_single_edge':qr(max(L)),
            'witness_stationary_factor':qr(max(E)),'minimum_mean_interval_outward_1e-5':[int(lo*100000//63),-int((-F)*100000//63)]}
if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=='--verify':
        f=Path(sys.argv[2]);d=json.loads(f.read_text());t=loadcert(P/d['base']);assert verify(t,forms(t),[Q(*x) for x in d['gauges']])==d['certificate'];print('verified global convex interval',d['certificate']['minimum_mean_interval_outward_1e-5']);sys.exit()
    f=Path(sys.argv[1]);t=loadcert(f);C=forms(t);x=real_run(C);v=verify(t,C,x)
    Path(sys.argv[2]).write_text(json.dumps({'base':f.name,'gauges':[qr(z) for z in x],'certificate':v},indent=2)+'\n');print(v['minimum_mean_interval_outward_1e-5'])
