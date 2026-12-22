#!/usr/bin/env python3
'''Actual pinned packet subtotals for all potential non-pure fifth-crossing shapes.'''
from pathlib import Path
from itertools import combinations
from collections import Counter
from functools import lru_cache
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc,basis,pin
from fmm_a2018_KW25_binary_full_shell import tensor,compact,check


def main():
    p,F=next(load());F=list(map(enc,F));E=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));A=json.load(open('FMM-A2114-six-crossings-circuits-and-supports-result.json'));P=E['packets'];assert p==E['source']==A['source']
    G=[[[F[g[i]][h]for i in E['bases'][j][h][0]]for h in range(3)]for j,g in enumerate(P)]
    K=json.load(open('FMM-A2061-KW-full-binary-native-one-plus-shell-result.json'));assert K['source']==p and not K['open']
    known={sum(1<<j for j in I):('A2061',I)for I,row in K['certificates'] if row[-1] and len(I)>=3}
    for fname in ('FMM-A2072-KW-two-relation-local-width-result.json','FMM-A2074-KW-length-five-full-width8-result.json'):
        X=json.load(open(fname));
        if 'rows' not in X:continue
        for row in X['rows']:
            if not row.get('proof'):continue
            U=set(row['I']);I=[j for j,g in enumerate(P)if set(g)<=U]
            if len(I)>=3:known.setdefault(sum(1<<j for j in I),(fname,list(row['I'])))
    cf=[[]for _ in range(len(P))]
    for b in sorted(known,key=int.bit_count):
        for j in range(len(P)):
            if b>>j&1:cf[j].append(b)
    gg={};count=Counter();RR=[]
    @lru_cache(None)
    def d(I):return tuple(len(basis(v for p in I for v in G[p][h])) for h in range(3))
    @lru_cache(None)
    def find(I):
        if not I:return ['base']
        if len(I)<=2:return ['A2052' if len(I)==1 else 'A2061 closure']
        mask=sum(1<<j for j in I)
        z=next((x for x in cf[min(I,key=lambda j:len(cf[j]))]if x&mask==mask),0)
        if z:return ['certified rank-tight superset',known[z]]
        dim=d(I);r=sum(len(P[i])for i in I)
        if max(dim)==r:return ['full flattening',dim]
        for n in range(1,len(I)//2+1):
            for U in combinations(I,n):
                V=tuple(i for i in I if i not in U);a=d(U);b=d(V)
                if any(x+y!=w for x,y,w in zip(a,b,dim)):continue
                if sum(len(P[j])for j in U)>max(a)+2 and sum(len(P[j])for j in V)>max(b)+2:continue
                X=find(U);Y=find(V)
                if X and Y:return ['BPR Thm4.17 direct',U,a,X,V,b,Y]
        I0=[j for i in I for j in P[i]];T0=[F[j]for j in I0];w,J0=pin(T0);T,e=compact(tensor([T0[j]for j in J0]));key=e,len(J0),frozenset(T)
        if key not in gg:gg[key]=check(T,e,len(J0))if J0 else ['all pins']
        if gg[key]:return ['physical pins + exact local lower',w,[I0[j]for j in J0],e,gg[key]]
        return None
    for I in A['supports']:
        q=find(tuple(I));count[len(I),q[0] if q else 'OPEN']+=1
        RR.append([I,q,d(tuple(I)),sum(len(P[i])for i in I)])
        if not q:print('open',RR[-1],flush=True)
    print('tally',sorted(count.items()),'cache',len(gg),flush=True)
    Path('FMM-A2115-six-crossing-actual-subtotals-result.json').write_text(json.dumps(dict(source=p,rows=RR,tally=[[x,y]for x,y in sorted(count.items())]))+'\n')

if __name__=='__main__':main()
