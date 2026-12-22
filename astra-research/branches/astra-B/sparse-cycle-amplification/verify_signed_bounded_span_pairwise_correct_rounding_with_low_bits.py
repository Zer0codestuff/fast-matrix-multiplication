#!/usr/bin/env python3
"""Signed F-lattice sidecar tests, including nonfitting short residuals."""
from itertools import product
from random import Random
import json
from pathlib import Path


def grid(x,p):
    return 1<<max(0,abs(x).bit_length()-p)


def rn(x,p):
    if not x:return 0
    d=grid(x,p)
    k,r=divmod(abs(x),d)
    q=(k+int(2*r>d or (2*r==d and k%2)))*d
    return q if x>0 else -q


def center(x,d):
    return (x+d//2)%d-d//2


def fits(x,p):
    return not x or abs(x).bit_length()-((abs(x)&-abs(x)).bit_length()-1)<=p


def tree(xs,p,rho,logs):
    a=[(q,0,q) for q in xs]
    m=1
    while len(a)>1:
        m*=2
        k=m.bit_length()-1
        L=1<<(rho+k+4)
        b=[]
        for (u,r,x),(v,t,y) in zip(a[::2],a[1::2]):
            T=rn(u+v,p)
            e=center(u%L+v%L-T%L,L)
            assert e==u+v-T
            R=r+t+e
            assert T+R==x+y and abs(R)<=2**rho*m
            if R and fits(R,p):
                # Corrected floating add, with representable exact residual.
                assert rn(R,p)==R
                Q=rn(T+R,p)
                logs['extra_p_adds']+=1
            elif R:
                # A nonfitting residual implies full mantissas fit low workspace.
                assert p<rho+k+4 and abs(T).bit_length()<=p+rho+k+1
                Q=rn(T+R,p)
                logs['short_integer_fallbacks']+=1
                if 'nonfit_example' not in logs:
                    logs['nonfit_example']=dict(p=p,rho=rho,u=u,v=v,T=T,R=R,Q=Q)
            else: Q=T
            R1=R+center(T%L-Q%L,L)
            assert Q==rn(x+y,p) and R1==x+y-Q
            assert 2*abs(R1)<=grid(Q,p)
            if u*v<0 and abs(T)*8<=max(abs(u),abs(v)):
                logs['severe_cancellations']+=1
                if T!=Q: logs['cancellation_repairs']+=1
            if Q*T<0:logs['sign_repairs']+=1
            if Q and T:
                gap=abs(Q-T)//grid(T,p)
                if gap>logs['max_T_grid_steps']:
                    logs['max_T_grid_steps']=gap
                    logs['distant_repair']=dict(u=u,v=v,T=T,R=R,Q=Q,p=p,rho=rho)
            logs['gates']+=1
            b.append((Q,R1,x+y))
        a=b
    assert a[0][0]==rn(sum(xs),p)


def support(p,rho):
    H=1<<(p-1)
    A=[k<<j for j in range(rho) for k in range(H,2*H)]+[H<<rho]
    return [-a for a in A]+[0]+A


def main():
    logs=dict(gates=0,extra_p_adds=0,short_integer_fallbacks=0,severe_cancellations=0,
              cancellation_repairs=0,sign_repairs=0,max_T_grid_steps=0)
    cases=0
    for xs in product(support(3,1),repeat=4):
        tree(xs,3,1,logs);cases+=1
    rand=Random(51349671)
    for p,r,w in ((3,5,16),(4,7,32),(8,8,64),(10,9,128)):
        A=support(p,r)
        for t in range(512):
            xs=[rand.choice(A) for _ in range(w)]
            tree(xs,p,r,logs);cases+=1
    assert logs['short_integer_fallbacks'] and logs['cancellation_repairs']
    return dict(cases=cases,**logs)


if __name__=='__main__':
    s=json.dumps(main(),indent=2,sort_keys=True)+'\n'
    Path('SIGNED-BOUNDED-SPAN-PAIRWISE-CORRECT-ROUNDING-WITH-LOW-BITS-REPLAY.json').write_text(s)
    print(s,end='')
