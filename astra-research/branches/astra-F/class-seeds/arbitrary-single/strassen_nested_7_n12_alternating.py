#!/usr/bin/env python3
"""Find, and verify, symmetric/alternating charts for the 7^3 residuals."""
from pair49_shrink import *
def annihilator(rows,n):
    B=system_cols(rows)
    V=[]
    for j in range(n):
        if j in B:continue
        x=1<<j
        for p,w in sorted(B.items()):
            x^=((x&w).bit_count()%2)<<p
        assert all((x&w).bit_count()%2==0 for w in rows)
        V.append(x)
    return V
def find(T,R,m,alt):
    a,b=(m+1)%3,(m+2)%3;d=R[a];assert d==R[b]==7
    M=[[xor_words(x[b] for x in T if (x[a]>>i&1) and (x[m]>>j&1)) for i in range(d)] for j in range(R[m])]
    for y in M:assert len(y)==d
    mat=lambda row,j:sum(1<<(i*d+j) for i in bits(row))
    equations=[mat(S[i],j)^mat(S[j],i) for S in M for i,j in combinations(range(d),2)]
    if alt:equations.extend(mat(S[i],i) for S in M for i in range(d))
    B=annihilator(equations,d*d);A=[]
    if len(B)>18:return len(B),None
    U=[0]
    for v in B:U.extend([v^x for x in U])
    for u in U:
        row=[(u>>(d*j))&127 for j in range(d)]
        if len(system_cols(row))!=d:continue
        X=[[xor_words(row[j] for j in bits(S[i])) for i in range(d)] for S in M]
        assert all((not alt or not (y[i]>>i&1)) and all((y[i]>>j&1)==(y[j]>>i&1) for j in range(d)) for y in X for i in range(d))
        A.append({'map_rows':row,'slice_rows':X})
    return len(B),A
if __name__=='__main__':
    F=json.loads((H/'pair49_deep_removals_classified_n12_nested7.json').read_text())
    out=[]
    for i,d in enumerate(F):
        R=d['rank_type'];T=d['terms']
        if R!=[7,7,7]:continue
        M=[]
        for m in range(3):
          c=find(T,R,m,True);s=find(T,R,m,False)
          M.append({'mode':m,'alternating':c,'symmetric':s})
        out.append({'type':i,'modes':M})
        print(i,[(x['alternating'][0],len(x['alternating'][1] or []),x['symmetric'][0],len(x['symmetric'][1] or [])) for x in M],flush=True)
    (H/'strassen_nested_7_n12_alternating.json').write_text(json.dumps(out,separators=(',',':'))+chr(10))
