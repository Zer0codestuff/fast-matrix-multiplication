"""Exploit <=4-slot shear interaction packets on all 144 maximal faces."""
from pathlib import Path
from fractions import Fraction as Q
import collections as co,itertools as it,json
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import outer
def blocks(L,active):
    D=co.defaultdict(set)
    for r in active:
        _,i,j=L[r];D[i].add(j);D[j].add(i)
    R=set(range(153));Q=[]
    while R:
        h=min(R);S={h};T=[h]
        while T:
            x=T.pop()
            for j in D[x]-S:S.add(j);T.append(j)
        R-=S;Q.append(tuple(sorted(S)))
    return Q
def pick(L):
    p,k=dependencies(L,m.P)
    bad={max(q)for q in k}
    return [A for j,A in enumerate(L)if j not in bad]
def capacities(S,B):
    maxima=[];allD=[[],[],[]]
    for indices in B:
        X=[[S[i][h]for i in indices]for h in range(3)]
        P=[pick(V)for V in X];maxima.append(max(map(len,P)))
        for h in range(3):
            a,b=(h+1)%3,(h+2)%3
            grid=[outer(U,V)for U,V in it.product(P[a],P[b])]
            allD[h].extend(grid)
    result=[]
    for h in range(3):
        C=allD[h]
        result.append((len(C),len(dependencies(C,m.P)[0])))
    return maxima,result
def main():
    H=[]
    B=m.evaluation(m.A['base']);L,_=m.labels(B);stats=co.Counter();partitions=set()
    for f,W in enumerate(m.G['maximal_faces']):
        W=set(W)
        u=[(Q((-1)**f,2+f%7)if j==54 else Q(5+i%8,8+f%5))if j in W else Q(j!=54)for i,j in enumerate(m.AX)]
        S=m.evaluation(u)
        Q0=blocks(L,{0,21}|(W&set(range(48))))
        partitions.add(tuple(Q0))
        M,D=capacities(S,Q0)
        e=sum(len(I)>r for I,r in zip(Q0,M))
        stats[str((e,*[n-r for n,r in D]))]+=1
        H.append(dict(face=f,blocks=Q0,pks=M,grids=D))
    print('distinct partitions',len(partitions),'stats',stats,flush=True)
    with Path('FMM-A1302-native-germ-packet-direct-sum-pilot-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
