from fractions import Fraction as F
import json
def zeros(m,n): return [[F(0) for _ in range(n)] for _ in range(m)]
def eye(n):
    a=zeros(n,n)
    for i in range(n): a[i][i]=F(1)
    return a
def tr(a): return list(map(list,zip(*a)))
def mul(a,b):
    return [[sum((x*y for x,y in zip(row,col)),F(0)) for col in zip(*b)] for row in a]
def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(a,c): return [[c*x for x in r] for r in a]
def comm(a,b): return add(mul(a,b),scale(mul(b,a),-1))
def join(a,b,c,d): return [r+s for r,s in zip(a,b)]+[r+s for r,s in zip(c,d)]
def diag(*blocks):
    n=sum(map(len,blocks)); a=zeros(n,n); j=0
    for b in blocks:
        for i,r in enumerate(b): a[j+i][j:j+len(b)]=r
        j+=len(b)
    return a
def rank(a):
    a=[r[:] for r in a]; m=len(a); n=len(a[0]); k=0
    for j in range(n):
        pos=next((i for i in range(k,m) if a[i][j]),None)
        if pos is None: continue
        a[k],a[pos]=a[pos],a[k]; d=a[k][j]; a[k]=[x/d for x in a[k]]
        for i in range(k+1,m):
            if a[i][j]:
                q=a[i][j]; a[i]=[x-q*y for x,y in zip(a[i],a[k])]
        k+=1
        if k==m: break
    return k
def sub(a,I,J): return [[a[i][j] for j in J] for i in I]
def ext(a,b,x,z,beta=F(0)):
    a1=join(a,x,tr(x),[[F(0)]])
    b1=join(b,z,tr(z),[[beta]])
    assert a1==tr(a1) and b1==tr(b1)
    assert comm(a1,b1)==zeros(len(a1),len(a1))
    return a1,b1
def collate(blocks):
    a=diag(*(x[0] for x in blocks)); b=diag(*(x[1] for x in blocks))
    keep=[]; rest=[]; i=0
    for aa,bb,n in blocks:
        keep+=list(range(i,i+n)); rest+=list(range(i+n,i+len(aa))); i+=len(aa)
    idx=keep+rest
    return sub(a,idx,idx),sub(b,idx,idx),len(keep)
J=[[F(0),F(1)],[F(1),F(0)]]
D=[[F(0),F(0)],[F(0),F(1)]]
A=join(J,eye(2),eye(2),zeros(2,2))
B=diag(D,D)
C=comm(A,B)
assert C==diag(comm(J,D),zeros(2,2)) and rank(C)==2
good=ext(J,D,[[F(0)],[F(1)]],[[F(1)],[F(0)]])
U=[[F(0),F(0)],[F(1),F(0)],[F(0),F(0)],[F(0),F(1)]]
V=tr(U)
assert mul(U,V)==B
AU=mul(A,U); VA=mul(V,A)
upper=join(A,scale(AU,-1),scale(VA,-1),mul(VA,U)),mul(U+eye(2),[r+s for r,s in zip(V,eye(2))])
assert mul(*upper)==mul(*upper[::-1])==zeros(6,6)
cases=0; entries=0; ledgers=0; points=0
for t in map(F,['1/2','1','2','3/5','7/11','19/3']):
    be=add(B,scale(mul(A,A),t*t))
    x=[[F(0)],[1/t],[F(0)],[F(0)]]; z=[[t],[F(0)],[F(0)],[F(0)]]
    bad=ext(A,be,x,z,1+t*t); points+=1
    assert comm(A,be)==C
    for k in range(1,5):
        for n in range(2*k+2,4*k+3):
            for b in range(1,min(k,(n-2*k)//2)+1):
                pad=n-2*k-2*b
                aa=diag(*([A]*b+[J]*(k-b)+[zeros(1,1)]*pad))
                bb=diag(*([B]*b+[D]*(k-b)+[zeros(1,1)]*pad))
                bbe=diag(*([be]*b+[D]*(k-b)+[zeros(1,1)]*pad))
                cb=comm(aa,bb); assert rank(cb)==rank(comm(aa,bbe))==2*k
                ub=[4*j+i for j in range(b) for i in (0,1)]
                vb=[4*j+i for j in range(b) for i in (2,3)]
                u=ub+list(range(4*b,4*b+2*(k-b)))
                outside=[i for i in range(n) if i not in u]
                assert rank(sub(cb,ub,ub))==2*b
                assert all(cb[i][j]==0 for i in outside for j in range(n))
                assert all(cb[i][j]==0 for i in range(n) for j in outside)
                assert sub(aa,vb,ub)==sub(aa,ub,vb)==eye(2*b)
                assert sub(aa,vb,vb)==zeros(2*b,2*b)
                assert sub(bb,vb,vb)==diag(*([D]*b))
                for i in vb:
                    assert all(aa[i][j]==0 for j in range(n) if j not in ub)
                    assert all(bb[i][j]==0 for j in range(n) if j not in vb)
                blocks=[(*bad,4)]*b+[(*good,2)]*(k-b)+[(zeros(1,1),zeros(1,1),1)]*pad
                ap,bp,N=collate(blocks)
                assert N==n and len(ap)==n+k and sub(ap,range(n),range(n))==aa and sub(bp,range(n),range(n))==bbe
                assert comm(ap,bp)==zeros(n+k,n+k)
                ap,bp,N=collate([(*upper,4)]*b+[(*good,2)]*(k-b)+[(zeros(1,1),zeros(1,1),1)]*pad)
                assert N==n and len(ap)==n+k+b and sub(ap,range(n),range(n))==aa and sub(bp,range(n),range(n))==bb
                assert comm(ap,bp)==zeros(n+k+b,n+k+b)
                for h in range(k,k+(b+1)//2):
                    for a in range(2*(h-k)+1):
                        for aa2 in range(2*(h-k)-a+1):
                            assert 2*(a+aa2)<2*b
                            ledgers+=1
                cases+=1; entries+=(n+k)**2+(n+k+b)**2
print(json.dumps(dict(rational_parameters=points,parametric_direct_sums=cases,commutation_entries=entries,integer_rank_ledger_cases=ledgers),sort_keys=True))
