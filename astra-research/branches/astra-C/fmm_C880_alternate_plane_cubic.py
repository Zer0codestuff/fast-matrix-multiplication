from fmm_C875_equal_ratio_gram_scout import *
def Z(a): return (a+3)*(a*a+3)/(36*(a-1)*(a+1))
def B(a): return (a*a+3)/12/(a+1)
def coefficient(B,C,U,T,f,g):
    return factor(4*B*U**2-12*B*T**2-24*C*U*T+U**2+3*T**2+f*g)
for ph in range(3):
    Rt=R**ph
    hK=Matrix([-6,-6])
    hL=Rt.T*Matrix([-6,6])
    atK=(hL.T*J).T
    atL=Rt*J*hK
    for sr,ss in itertools.product((1,-1),repeat=2):
        BP,CP=B(n),-sr*Z(n)
        BL,CL=B(m),ss*Z(m)
        U,T=atK
        fv=m; gv=m+12*(U*CP-T*BP)
        ek=coefficient(BP,CP,U,T,fv,gv)
        U,T=atL
        gv=n; fv=n+12*(BL*T-CL*U)
        el=coefficient(BL,CL,U,T,fv,gv)
        print(ph,sr,ss,ek,el)
