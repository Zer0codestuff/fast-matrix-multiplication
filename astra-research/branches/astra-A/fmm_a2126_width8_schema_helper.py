from itertools import product

def projected_archive(p):
    Z=list(map(int,p.read_text().split()));x,y,z,n=Z[:4];assert (x,y,z)==(6,6,8)and len(Z)==4+3*n and len(set(tuple(Z[i:i+3])for i in range(4,len(Z),3)))==n
    C=[];T=[];X=[];Y=[];bridge=mixed=0
    for a,b,w in zip(Z[4::3],Z[5::3],Z[6::3]):
        assert all((a,b,w))
        W=sum((w>>(6*j+i)&1)<<(8*i+j)for i,j in product(range(6),range(8)))
        v=sum(((b>>(8*i))&63)<<(6*i)for i in range(6));u=sum(((W>>(8*i))&63)<<(6*i)for i in range(6));t=sum((b>>(8*i+6)&1)<<i for i in range(6));s=sum((W>>(8*i+7)&1)<<i for i in range(6))
        vextra=sum(192<<(8*i)for i in range(6))&b;uextra=sum(192<<(8*i)for i in range(6))&W
        mixed+=bool(vextra and u or uextra and v);bridge+=bool(vextra and v and u or uextra and v and u)
        C.append((a,b,W));T.append((a,v,u));X.append(t);Y.append(s)
    r=int(p.stem.split('-cr')[-1].split('-')[0]);assert r==sum(all(t)for t in T)
    return C,T,X,Y,dict(bridge=bridge,mixed=mixed)
