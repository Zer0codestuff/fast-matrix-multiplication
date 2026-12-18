#!/usr/bin/env python3
"""Expand all reported affine W masks and test compatibility in the full quotient."""
from lift_core import *
from prepare_rankone_rescue import load_pairs
import json
from sys import argv


def rank1_with_slice(shape,axis,x,a,b):
    p=[0,0,0];p[axis]=x
    j,k=[i for i in range(3) if i!=axis];p[j]=a;p[k]=b
    return tuple(p),rank1(*p,shape)


def build(seed,filebase):
    s,terms,T=canonical_library(seed);R=residual(terms,s,T)
    Q=BinaryQuotient.build(jacobian(terms,s),4096,R);d=len(Q.free)
    pairs=load_pairs('at47_two_slice_'+filebase+'_results.txt')
    records=[dict(pair=p,projected_masks=[0,0],maps=[{},{}],full_survivor=None) for p in pairs]
    for line in open('at47_rankone_rescue_'+filebase+'_results.txt'):
        fields=line.split()
        if fields[0]!='witness':continue
        i,side,a,b,nn,*null=map(int,fields[1:]);assert nn==len(null)
        axis,x=records[i]['pair'][(2*side):(2*side+2)]
        for k in range(1<<nn):
            v=b^xor_words(null[b] for b in bits(k));assert v
            f,t=rank1_with_slice(s,axis,x,a,v)
            syn=Q.project(t)
            records[i]['projected_masks'][side]+=1
            records[i]['maps'][side].setdefault(syn,[]).append(f)
    for row in records:
        X,Y=row.pop('maps'); row['distinct_full_syndromes']=[len(X),len(Y)]
        succ=[(i,i^Q.target) for i in X if (i^Q.target) in Y]
        row['full_compatible_syndrome_pairs']=len(succ)
        row['full_compatible_factors']=sum(len(X[x])*len(Y[y]) for x,y in succ)
        if succ:
            x,y=succ[0];row['first_witness']=[X[x][0],Y[y][0]]
    return records

if __name__=='__main__':
    family=argv[1] if len(argv)>1 else 'native'
    data=build('alphatensor_factorizations_f2.npz',family)
    print(json.dumps({'slice_pairs':len(data),'supplementary_rank2_feasible':sum(bool(x['full_compatible_factors']) for x in data),'records':data},indent=2))
