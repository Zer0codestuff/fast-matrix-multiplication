#!/usr/bin/env python3
"""Replay the exact DPS path constants and rounded butterfly moment law in D852."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import hashlib,json
from verify_D819_public_DPS48_SLP_signed_forward_error import parse

def rowsq(a): return [sum(x*x for x in r) for r in a]
def gersh(A):
    return max(sum(abs(sum(x*y for x,y in zip(row,other))) for other in A) for row in A)

def butterfly():
    x=[Q(5,8),Q(-1,4),Q(1,16),Q(13,16)]
    sy=[(1,1,1,1),(1,-1,1,-1),(1,1,-1,-1),(1,-1,-1,1)]
    y=[sum(z*t for z,t in zip(x,r))/2 for r in sy]
    ey=[0]*4;v=Q(1,16);err=0
    z=[x[0]+x[1],x[0]-x[1],x[2]+x[3],x[2]-x[3]]
    for sgn in product((-1,1), repeat=8):
        a,b,c,d=[z[i]*(1+sgn[i]*v) for i in range(4)]
        rr=[(a+c)/2,(b+d)/2,(a-c)/2,(b-d)/2]
        yy=[rr[j]*(1+sgn[4+j]*v)for j in range(4)]
        err+=sum((a-b)**2 for a,b in zip(y,yy))
        for j in range(4):ey[j]+=yy[j]/256
    assert ey==y
    err/=256
    assert err==(2*v*v+v**4)*sum(t*t for t in x)
    return dict(pinned_input=list(map(str,x)),rounding_branches=256,exact_total_variance=str(err))

def main():
    T=[parse(Path(f'D818-public-accurate48-{tag}.slp'),n,r) for tag,n,r in [('L',16,48),('R',16,48),('P',48,16)]]
    depth=[max(z[2])for z in T];assert depth==[6,7,8]
    l,la=map(rowsq,T[0][:2]);r,ra=map(rowsq,T[1][:2]);w=rowsq(zip(*T[2][0]))
    b1=[x*R+L*y for L,R,x,y in zip(l,r,la,ra)]
    b2=[x*y for x,y in zip(la,ra)]
    assert sum(L*R for L,R in zip(l,r))==1056
    assert (sum(b1),sum(b2))==(7416,10488)
    e1=sum(wi*i for wi,i in zip(w,b1));e2=sum(wi*i for wi,i in zip(w,b2))
    assert (e1,e2)==(3304,4216)
    p,pabs=map(gersh,T[2][:2]);assert (p,pabs)==(Q(11,2),15)
    ep=Q(1,4096);A=1056+ep*sum(b1)+ep**2*sum(b2);B=sum(b1)+ep*sum(b2);E=e1+ep*e2
    cp=pabs*A+E;cf=pabs*A+p*B
    assert cp<19173 and cf<56670
    # Return integer bit-gap sufficient at every instance; compare the exact
    # rational square because the asymptotic statements do not use floating logs.
    tab=[]
    for h in range(9):
        s=4**h;D=max(2*(h+1)+8,4*h);den=2*56684*(s*s+2)*D
        g=(den-1).bit_length();g=(g+1)//2
        assert 2**(2*g)>=den>2**(2*g-2)
        assert Q(1,4)+Q(s,2*256*(s*s+2))<=Q(257,1024)
        tab.append(dict(s=s,linear_path_depth_guard=D,extra_binary_significand_bits_sufficient=g))
    # Certify the advertised RMS
    # constant 2 exp((1/4+1/1024)/2) < 2.27 with a geometric remainder.
    t=Q(257,2048)
    exp2=1+t+t*t/2+(t**3/6)/(1-t/4)
    assert 2*exp2<Q(227,100)
    out=dict(depths=depth,base_unweighted_pair_energy=1056,unweighted_pair_correction_by_epsilon=[7416,10488],
             weighted_pair_correction_by_epsilon=[3304,4216],output_exact_and_path_gram_caps=[str(p),str(pabs)],
             proved_propagation_and_forcing_caps=[str(cp),str(cf)],rounded_butterfly=butterfly(),
             sufficient_mixed_precision_examples=tab,RMS_prefactor_cap='227/100')
    data=json.dumps(out,indent=2)+'\n';Path('verify-D852-full-mixed-precision-trace-lift.json').write_text(data)
    print(hashlib.sha256(data.encode()).hexdigest(),json.dumps(out,indent=2))
if __name__=='__main__':main()
