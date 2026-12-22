#!/usr/bin/env python3
'''Extract true direct components of the three novel compact residuals.'''
from pathlib import Path
from itertools import product
import json
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank
from fmm_a2018_KW25_binary_full_shell import tensor,check
from fmm_a2143_open_subtotal_compact_witnesses import coord


def chart(F):
    n=len(F);S=[{i}for i in range(n)];
    def join(J):
        H=set.union(*(S[i]for i in J))
        for i in H:S[i]=H
    for h in range(3):
        P={}
        for i,t in enumerate(F):
            v=1<<i;x=t[h]
            while x:
                h0=x.bit_length()-1
                if h0 in P:y,w=P[h0];x^=y;v^=w
                else:P[h0]=(x,v);break
            if not x:join(list(inds(v)))
    D=sorted(set(tuple(sorted(J)) for J in S))
    assert all(sum(rank([F[i][h]for i in J])for J in D)==rank([f[h]for f in F]) for h in range(3))
    return D

def main():
    D=json.load(open('FMM-A2143-open-subtotal-compact-jobs.json'))['jobs'];seen=set();O=[];J=[]
    for i,T in enumerate(D):
        S=tuple(T['active']);
        if S in seen:continue
        seen.add(S);F=T['terms'];K=chart(F);A=[]
        for I in K:
            G=[F[i]for i in I];W=[coord([t[h]for t in G])for h in range(3)];d=tuple(s[1]for s in W);V=[[W[h][0](t[h])for h in range(3)]for t in G];T0=tensor(V);r=len(I);q=check(T0,d,r)
            row=dict(source_job=i,n=r,d=d,old_idx=I,proof=q,terms=V);A.append(row)
            if not q:J.append(row)
            print('source',i,'component',len(I),d,'proof',q,flush=True)
        O.append(A)
    Path('FMM-A2146-open-direct-components-result.json').write_text(json.dumps(O,indent=2)+'\n')
    with Path('FMM-A2146-open-direct-components-jobs.txt').open('x')as file:
        file.write(str(len(J))+'\n')
        for x in J:
            file.write(' '.join(map(str,(len(x['terms']),*x['d'],x['n'])))+'\n')
            for v in x['terms']:file.write(' '.join(map(str,v))+'\n')
    Path('FMM-A2146-open-direct-components-jobs.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
if __name__=='__main__':main()
