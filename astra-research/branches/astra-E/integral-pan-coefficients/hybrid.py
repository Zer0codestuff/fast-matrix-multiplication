#!/usr/bin/env python3
"""Selective virtual-box unaggregation, retaining a single global bank of Pan corrections."""
from pair_dependencies import *
import hashlib

G0=(((0,0,1),(1,1,1)),((0,0,1),(1,1,1)),((0,0,1),(1,1,1)))
ST=[
 G0,
 (((1,0,1),(1,1,1)),((0,0,1),),((1,0,1),(1,1,-1))),
 (((0,0,1),),((0,1,1),(1,1,-1)),((0,1,1),(1,1,1))),
 (((1,1,1),),((1,0,1),(0,0,-1)),((0,0,1),(1,0,1))),
 (((0,0,1),(0,1,1)),((1,1,1),),((0,0,-1),(0,1,1))),
 (((1,0,1),(0,0,-1)),((0,0,1),(0,1,1)),((1,1,1),)),
 (((0,1,1),(1,1,-1)),((1,0,1),(1,1,1)),((0,0,1),)),
]
def native_winograd():
    a,b,c,d=[{(i,j):1}for i,j in product(range(2),repeat=2)]
    e,f,g,h=[{(i,j):1}for i,j in product(range(2),repeat=2)]
    s1=add(c,d);s2=add(s1,neg(a));s3=add(a,neg(c));s4=add(b,neg(s2))
    t1=add(f,neg(e));t2=add(h,neg(t1));t3=add(h,neg(f));t4=add(t2,neg(g))
    A=[a,b,s4,d,s1,s2,s3];B=[e,g,h,t4,t1,t2,t3]
    P=[{i:1}for i in range(7)]
    u1=add(P[0],P[1]);u2=add(P[0],P[5]);u3=add(u2,P[6]);u4=add(u2,P[4])
    Y=[u1,add(u4,P[2]),add(u3,neg(P[3])),add(u3,P[4])]
    C=[{}for _ in range(7)]
    for ij,v in zip(product(range(2),repeat=2),Y,strict=True):
        for r,c in v.items():C[r][ij]=c
    return tuple(tuple(tuple((i,j,c)for (i,j),c in u.items())for u in t)for t in zip(A,B,C,strict=True))
W15=native_winograd()
def make2(Z,F,blocks=W15):
    A,B,C=Z;T=[]
    for t in blocks:
        rr=[]
        for a,b,o,m in zip((A,B,A),(B,C,C),t,F,strict=True):
            Q=defaultdict(int)
            for x,y,z in o:
                for k,v in m[a[x],b[y]].items():Q[k]+=z*v
            rr.append({j:u for j,u in Q.items()if u})
        if all(rr):T.append(tuple(rr))
    return T
def ordinary_box(F,i,j,k):
    cut=lambda u:[u[q:q+2]for q in range(0,len(u),2)]
    R=[]
    for A,B,C in product(*map(cut,(i,j,k))):
        if len(A)==len(B)==len(C)==2:R.extend(make2((A,B,C),F))
        else:
            for a,b,c in product(A,B,C):
                t=(F[0][a,b],F[1][b,c],F[2][a,c])
                if all(t):R.append(t)
    return R
def reroute(q,g,replace,swap=True,move_removed_zeros=True):
    assert g%2==0 and 2<=g<=q
    h=q+g;n=q+h
    source=next(z for z in load() if z['file']=='derived/section2/2x2x2-r7-derived-e90d233.json')
    z=parse(source);ww=[(q,h)]*3
    shapes=((h,q,q),(h,h,q),(h,h,h),(q,h,h),(q,q,h),(q,q,q),(h,h,h))
    f=[coef(n,tuple(g[j]for g in z),ww,s0)for j,s0 in enumerate(shapes)]
    R=pair_terms(shapes[0],shapes[4],f[0],f[4],(h,q,q))+pair_terms(shapes[3],shapes[1],f[3],f[1],(q,h,h))
    I=list(range(h));L=I[:q];H=I[q:]; S=I[:]
    if swap:
        for i in range(g):S[i],S[q+i]=S[q+i],S[i]
    J=I[:]
    t=min(g,q-g) if move_removed_zeros else 0
    for j in range(t):J[g+j],J[q+j]=J[q+j],J[g+j]
    FA=[f[2][0],f[2][1],f[2][2]]
    GB=[{(j,k):f[6][0][J[j],k]for j,k in product(I,repeat=2)},
        {(k,i):f[6][1][k,S[i]]for k,i in product(I,repeat=2)},
        {(j,i):f[6][2][J[j],S[i]]for j,i in product(I,repeat=2)}]
    A,B,C=FA;U,V,W=GB
    def use(i,j,k):return not(replace and j in H and (i in H or k in H))
    box0=H,I,H;box1=H,H,L  # Second product native orientation J,K,I.
    parts=dict()
    N=[]
    for i,j,k in product(I,repeat=3):
        F=(add(A[i,j],U[j,k]),add(B[j,k],V[k,i]),add(C[i,k],W[j,i]))
        if use(i,j,k):
            if all(F):N.append(F)
        else:
            assert not (A[i,j] and B[j,k] and C[i,k])
    parts['remaining_aggregate']=len(N)
    P=[]
    for k,i in product(I,repeat=2):
        F=add(*(add(A[i,j],U[j,k])for j in I if use(i,j,k))),V[k,i],neg(C[i,k])
        if all(F):P.append(F)
    for j,k in product(I,repeat=2):
        F=U[j,k],B[j,k],neg(add(*(add(C[i,k],W[j,i])for i in I if use(i,j,k))))
        if all(F):P.append(F)
    for i,j in product(I,repeat=2):
        F=A[i,j],add(*(add(B[j,k],V[k,i])for k in I if use(i,j,k))),neg(W[j,i])
        if all(F):P.append(F)
    parts['corrections']=len(P)
    X=[]
    if replace:
        X=ordinary_box(GB,*box0)+ordinary_box(GB,*box1)
    parts['ordinary_boxes']=len(X)
    left=[len(R),len(N),len(P),len(X)]
    # Core immaterial when comparing paired structure. Use public leaves where present.
    L0,detail=leaf((q,q,q),[source]) if q==9 else leaf((q,q,q),load()) if q in (10,12) else (None,None)
    if L0 is not None:T=ordinary(f[5],L0)
    else:
        T=[(f[5][0][i,j],f[5][1][j,k],f[5][2][i,k])for i,j,k in product(range(q),repeat=3)]
        detail={'type':'classical'}
    F=R+N+P+X+T
    return n,F,dict(parts=parts,base_parts=left,low_core=len(T),core_source=detail,
                    q=q,g=g,tail_swap=swap,removed_mask_zero_count=g-t,source=source['file'],source_snapshot=sh(CAT),hybrid=replace)
def main():
    for q,g in (tuple(map(int,u.split(','))) for u in sys.argv[1:]) if len(sys.argv)>1 else [(4,2),(4,4),(5,2),(9,2),(10,2),(12,2),(10,4)]:
        n=2*q+g;J=[]
        label=f"q{q}"+(f"g{g}" if g!=2 else "")

        for replace in (False,True):
            n,F,extra=reroute(q,g,replace)
            r=len(F)
            print(n,r,extra,flush=True)
            test=check(n,F)
            p=HERE/f'rerouted-{label}-{int(replace)}-m{r}.json.gz'
            a=dict(shape=[n]*3,construction=extra,exact=test,
                factors=[[[[i,c]for i,c in sorted(u.items())]for u in t]for t in F])
            p.write_bytes(gzip.compress((json.dumps(a,separators=(',',':'))+'\n').encode(),mtime=0))
            J.append(dict(file=p.name,sha=sh(p),**test,detail=extra))
        assert J[0]['rank']-J[1]['rank']==(g*g//4)*(q+g//2-q%2)-max(0,2*g-q)
        (HERE/f'rerouted-{label}-replay.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':main()
