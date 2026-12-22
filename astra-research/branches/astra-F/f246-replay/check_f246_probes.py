#!/usr/bin/env python3
from pathlib import Path
src=Path(__file__).parent.parent/'f244-replay'/'check_f244.py'
prefix=src.read_text().split('def one(')[0]
exec(compile(prefix,str(src),'exec'))
def one(m,dump=False):
    n=3*m;T=companion([Q(1),Q(1),Q(0),Q(1)]);M=bd([T]*m)
    s=(n+1)//2;ds=[3]*m+[0]*(s-m)
    Vs=[[Q(int(i==3*j)) for i in range(n)] for j in range(m)]+[[Q(0)]*n for _ in range(s-m)]
    def basis():
        return tr(sum([list(cpow(M,v,d)) for d,v in zip(ds,Vs)],[]))
    while max(ds)-min(ds)>1:
        i,j=ds.index(max(ds)),ds.index(min(ds));L,d=ds[i],ds[j]
        W=basis();row=inv(W)[sum(ds[:i])+L-1]
        wo=list(cpow(M,Vs[j],d+1))[-1]
        a=sum(x*y for x,y in zip(row,wo));c=1-a
        vv=list(cpow(M,Vs[i],L-d))[-1]
        Vs[j]=[x+c*y for x,y in zip(Vs[j],vv)]
        ds[i]-=1;ds[j]+=1
        assert all(x.denominator==1 for a in inv(basis()) for x in a)
    P=basis();Pi=inv(P);N=mm(mm(Pi,M),P)
    if m not in (1,2):
        small=[one(2,True)['product_tape']]*(m//2)+([one(1,True)['product_tape']] if m%2 else [])
        tape=[];offset=0
        for packet in small:
            q=len(packet[0][0])
            tape.extend([([Q(0)]*offset+[Q(x) for x in a]+[Q(0)]*(n-offset-q),[Q(0)]*offset+[Q(x) for x in b]+[Q(0)]*(n-offset-q),[Q(x) for x in c]) for a,b,c in packet])
            offset+=q
    else:
        shifts=[-1,-1] if m==1 else [-1,-1,0]
        tags_by_chain=[list(range(k,k+d)) for k,d in zip(shifts,ds)]
        dd=bd([companion(prod_tags(z)) for z in tags_by_chain])
        W=bd([[[Q(a)**j for j in range(len(z))] for a in z] for z in tags_by_chain])
        L,R=mm(P,inv(W)),mm(W,Pi)
        tags=sum(tags_by_chain,[])
        tape=[(tr(L)[j],R[j],[Q(1),Q(tags[j])]) for j in range(n)]
        start=0
        for d in ds:
            j=start+d-1;start+=d
            diff=[[N[i][j]-dd[i][j]] for i in range(n)]
            a=[v[0] for v in mm(P,diff)];b=Pi[j]
            tape.append((a,b,[Q(0),Q(1)]))
    assert len(tape)==n+s and all(x.denominator==1 for term in tape for bank in term for x in bank)
    assert all(any(v) for term in tape for v in term)
    assert max(abs(x) for t in tape for v in t for x in v)==1
    for slot,Ans in enumerate([ident(n),M]):
        for i in range(n):
            for j in range(n):
                assert Ans[i][j]==sum(a[i]*b[j]*c[slot] for a,b,c in tape)
                # With input flattened by lane j, this is a literal linear probe on XY.
                li,ri=divmod(i,3);lj,rj=divmod(j,3)
                want=(int(ri==rj) if slot==0 else T[ri][rj]) if li==lj else 0
                assert Ans[i][j]==want
    result=dict(inner_lanes=m,rank=len(tape),independent_lane_rank=5*m,coefficient_equations=2*n*n,integer=True,strict_ternary=True)
    if dump: result['product_tape']=[[[int(x) for x in v] for v in term] for term in tape]
    return result
print(json.dumps(dict(status='PASS',fixtures=[one(m,m in (1,2)) for m in (1,2,3,4,8)]),indent=2))
