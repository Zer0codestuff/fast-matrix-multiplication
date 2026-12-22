#!/usr/bin/env python3
"""Exact low-residue and neighbor tests for positive multibinade sums."""
from bisect import bisect_left
from itertools import product
from random import Random
import json
from pathlib import Path


def geom(H,rho,mmax):
    return [k << j for j in range((rho+mmax.bit_length()-1)+1) for k in range(H,2*H)]


def nearest(G,H,x):
    i=bisect_left(G,x)
    if G[i]==x: return i
    a,b=G[i-1:i+1]
    near=x-a,b-x
    if near[0]!=near[1]:return i-1 if near[0]<near[1] else i
    pa=(a>>(a//H).bit_length()-1)%2
    pb=(b>>(b//H).bit_length()-1)%2
    assert pa!=pb
    return i-1 if pa==0 else i


def run_case(xs,H,rho,logs):
    w=len(xs)
    G=geom(H,rho,w)
    A=[(q,0,q) for q in xs]
    m=1
    while len(A)>1:
        B=[]
        m*=2
        k=m.bit_length()-1
        modulus=1<<(rho+k+4)
        for (u,r,a),(v,t,b) in zip(A[::2],A[1::2]):
            rough=nearest(G,H,u+v)
            T=G[rough]
            assert u<=T and v<=T
            D=1<<((T//H).bit_length()-1)
            assert m<=D<=m*(1<<rho)
            E=(u%modulus+v%modulus-T%modulus+modulus//2)%modulus-modulus//2
            assert E==u+v-T and 2*abs(E)<=D
            R=r+t+E
            assert 2*abs(R)<=3*D and T+R==a+b
            ideal=nearest(G,H,a+b)
            displacement=ideal-rough
            assert abs(displacement)<=1
            choices = [rough]
            if R and 0<=rough+(1 if R>0 else -1)<len(G):
                choices.append(rough+(1 if R>0 else -1))
            best=min(choices,
                     key=lambda j:(abs(R-(G[j]-T)),(G[j]>>(G[j]//H).bit_length()-1)%2))
            assert best==ideal
            rr=R-(G[best]-T)
            assert rr==a+b-G[best]
            logs['gates']+=1
            if (u//H).bit_length()!=(v//H).bit_length():
                logs['unequal_child_binades']+=1
            if (G[best]//H).bit_length()!=(T//H).bit_length():
                logs['corrected_binade']+=1
            if displacement:
                logs['changed_local_rounded_value']+=1
                dist=abs(u+v-T)
                # Is the local crude sum at an exact midpoint?
                is_tie=any(abs(u+v-G[t])==dist for t in (rough-1,rough+1) if 0<=t<len(G))
                if not is_tie:
                    logs['nontie_corrections']+=1
                    if logs.get('example') is None:
                        logs['example']=dict(p=H.bit_length(),rho=rho,xs=xs,m=m,Q_l=u,Q_r=v,
                                             T=T,R=R,correct=G[best])
            logs['max_abs_neighbor_steps']=max(logs['max_abs_neighbor_steps'],abs(displacement))
            B.append((G[best],rr,a+b))
        A=B
    assert A[0][0]==G[nearest(G,H,sum(xs))]


def main():
    logs=dict(gates=0,unequal_child_binades=0,corrected_binade=0,changed_local_rounded_value=0,
              nontie_corrections=0,max_abs_neighbor_steps=0)
    cases=0
    H,rho=4,1
    leaf=[x for x in geom(H,rho,1) if H<=x<=H*(1<<rho)]
    for xs in product(leaf,repeat=4):
        run_case(xs,H,rho,logs);cases+=1
    rng=Random(51349671)
    for H,rho,w in ((8,2,8),(16,2,16),(32,3,32),(128,4,64),(512,5,128)):
        leaf=[x for x in geom(H,rho,1) if H<=x<=H*(1<<rho)]
        for rep in range(256):
            xs=[rng.choice(leaf) for _ in range(w)]
            run_case(xs,H,rho,logs);cases+=1
    assert logs['corrected_binade'] and logs['nontie_corrections']
    return dict(cases=cases,**logs)


if __name__=='__main__':
    s=json.dumps(main(),indent=2,sort_keys=True)+'\n'
    Path('POSITIVE-BOUNDED-SPAN-PAIRWISE-CORRECT-ROUNDING-WITH-LOW-BITS-REPLAY.json').write_text(s)
    print(s,end='')
