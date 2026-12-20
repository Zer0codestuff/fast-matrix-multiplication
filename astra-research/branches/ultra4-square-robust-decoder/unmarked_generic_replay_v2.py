#!/usr/bin/env python3
"""Blind exact replay at r=2 with only two low marginals, and no named pair."""
from random import Random
import numpy as np
from mod_exact import P,rank
from decoder_replay_v2 import target,jordan_chart
from generic_replay_v3 import shear,int_act,determinant_poly,FactoredJets
from two_low_replay_v4 import recover

def build():
    n=3;d=n*n;T=target(n);E=np.zeros_like(T)
    B=[1*n+2,0*n+2]
    C=[1*n+1,1*n+0]
    W=[[1,3],[5,-2]]
    for i in range(2):
        for j in range(2):
            E[j*n+i,B[i],C[j]]=W[i][j]
    R=Random(1532133)
    G=[shear(d,R,3)for _ in range(3)]
    H=int_act(T,G);F=int_act(T+E,G)
    assert [rank(np.moveaxis(F-H,i,0).reshape(d,-1))for i in range(3)]==[4,2,2]
    return F,H

def main():
    S,H=build();p=P;R=Random(196457);n=3;r=2;charts=[]
    for a in range(3):
        F=np.moveaxis(S,a,0)
        det=determinant_poly(F)
        _,g=det.factor_list()
        observed=sorted((f.total_degree(),e)for f,e in g)
        expected=[(3,3)] if a==0 else [(3,1),(6,1)]
        assert observed==expected,(a,observed)
        f=next(f for f,e in g if f.total_degree()==3)
        DD=FactoredJets(f,n,r,R,p)
        M,stats=jordan_chart(F%p,n,r,R,p,oracle=DD)
        charts.append(M)
        print('exact factor chart in blinded coordinates',a,observed,'jets',stats,flush=True)
    answers=[]
    for missed in (2,1,0):
        i,j=(missed+1)%3,(missed+2)%3
        order=(missed,i,j)
        for seed in range(10):
            try:
                U,e,L=recover(S.transpose(order)%p,n,r,[charts[i],charts[j]],Random(seed),p,generic=True)
                break
            except AssertionError as ex:
                assert str(ex)=='no verified two-chart decoder orientation',str(ex)
        else:
            print('replay rejected marked pair',i,j,flush=True)
            continue
        U=U.transpose(np.argsort(order))
        assert np.array_equal(U,H%p)
        answers.append((i,j))
        print('independently checked',n**6,'hidden true coefficients for pair',i,j,
              'orientation',e,'max CUR attempts',max(t for t,_ in L),flush=True)
    assert answers==[(1,2)],answers
    print('full blind unordered two-low',n,r,'actual residual marginals',(4,2,2),'unique accepted pair',answers[0],flush=True)

if __name__=='__main__':main()

