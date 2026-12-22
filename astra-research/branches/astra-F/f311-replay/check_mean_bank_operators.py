from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
anc=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(anc/'astra-F'/'f295-replay'))
from check_strassen_valuation import U,V,C,brent

def matrix(rows,cols,f):return [[f(i,j) for j in range(cols)] for i in range(rows)]
def avg(mats):
    q=len(mats);x=mats[0]
    return matrix(len(x),len(x[0]),lambda i,j:F(sum(w[i][j] for w in mats),q))
def sumM(mats):
    x=mats[0]
    return matrix(len(x),len(x[0]),lambda i,j:sum(w[i][j] for w in mats))
def kprod(a,b):
    m,n=len(b),len(b[0])
    return matrix(len(a)*m,len(a[0])*n,lambda i,j: a[i//m][j//n]*b[i%m][j%n])
def gg(a,lt):
    if not lt:a=list(zip(*a))
    return [[sum(x*y for x,y in zip(u,v)) for v in a] for u in a]
def pd(A,b):
    H=[[F(b*int(i==j)-x) for j,x in enumerate(row)]for i,row in enumerate(A)]
    for i in range(len(A)):
        a=H[i][i];assert a>0
        for j in range(i+1,len(A)):
            for k in range(i+1,len(A)):
                H[j][k]-=H[j][i]*H[i][k]/a
def G(g,t):
    p,h,q=g;a,b,c=t
    return [a[i^(2*p+h)]for i in range(4)],[b[i^(2*h+q)]for i in range(4)],[c[i^(2*q+p)]for i in range(4)]
def op(bank):
    return [sumM([matrix(4,4,lambda i,j:abs(c[x]*a[i]*b[j])) for a,b,c in bank]) for x in range(4)]
# Coordinates a+b*r with r²=1-r and r=(sqrt5-1)/2.
def sub(u,v):return (u[0]-v[0],u[1]-v[1])
def add(u,v):return (u[0]+v[0],u[1]+v[1])
def scale(c,u):return (c*u[0],c*u[1])
def mul(u,v):return (u[0]*v[0]+u[1]*v[1],u[0]*v[1]+u[1]*v[0]-u[1]*v[1])
def dot(m,v):
    ans=(0,0)
    for x,y in zip(m,v):ans=add(ans,scale(x,y))
    return ans
def main():
    s=list(zip(U,V,C));allg=list(product(range(2),repeat=3))
    banks=[[G(g,t) for t in s] for g in allg]
    Brent=sum(brent(b,2) for b in banks)
    assert Brent==512
    E=list(map(op,banks));M=[avg([e[x] for e in E])for x in range(4)]
    F0=[[[r for row in e for r in row] for e in b] for b in E]
    FM=avg(F0)
    gm=gg(FM,False)
    gt=matrix(16,16,lambda i,j:gm[4*(i//4)+(j%4)][4*(j//4)+(i%4)])
    assert all(sum(row)==16 for row in gt)
    assert sum(map(sum,FM))==32
    assert all(min(row)>=0 for row in gt)
    mu=(F(3,2),1);ms=[]
    for x in range(4):
        l=[(1,0)if i//2==x%2 else (0,1) for i in range(4)]
        r=[(1,0)if j%2==x//2 else (0,1) for j in range(4)]
        assert [dot(u,r)for u in M[x]]==[mul(mu,u)for u in l]
        assert [dot(u,l)for u in zip(*M[x])]==[mul(mu,u)for u in r]
        ms.append((l,r))
    # mean contracted scalar weight: divide by both vector norms' product = 2+2r².
    for e in E:
        v=(0,0)
        for x,i,j in product(range(4),repeat=3):
            l,r=ms[x]
            v=add(v,scale(e[x][i][j],mul(l[i],r[j])))
        assert scale(F(1,4),v)==mul(mu,(4,-2))
    tK=[[[matrix(4,4,lambda i,j:abs(c[x]*a[i]*b[j])) for a,b,c in bank]
          for x in range(4)]for bank in banks]
    tS=[[matrix(4,16,lambda x,j:abs(c[x]*a[j//4]*b[j%4])) for a,b,c in bank]for bank in banks]
    Kgram=[[avg([sumM([gg(k,lr)for k in G[x]])for G in tK])for lr in (True,False)]for x in range(4)]
    SGram=[avg([sumM([gg(k,lr)for k in G])for G in tS])for lr in (True,False)]
    for x in range(4):
        assert all(max(map(sum,gg(k,True)))<=4 for G in tK for k in G[x])
        for g in Kgram[x]:pd(g,4)
    assert all(max(map(sum,gg(k,True)))<=8 for G in tS for k in G)
    assert list(map(lambda x:max(map(sum,x)),SGram))==[14,8]
    ct=0
    for x,y in ((0,3),(1,2),(3,3)):
        for mode in ('E','Gleft','Gright'):
            if mode=='E':
                a=[e[x]for e in E];b=[e[y]for e in E]
                c,d=M[x],M[y]
            else:
                lr=mode=='Gleft';g=0 if lr else 1
                a=[sumM([gg(k,lr) for k in bank[x]])for bank in tK]
                b=[sumM([gg(k,lr) for k in bank[y]])for bank in tK]
                c,d=Kgram[x][g],Kgram[y][g]
            passmat=avg([kprod(i,j)for i,j in product(a,b)])
            assert passmat==kprod(c,d)
            ct+=1
    assert avg([kprod(a,b) for a,b in product(F0,F0)])==kprod(FM,FM)
    assert F(2118,1000)**2-F(2)*F(2118,1000)+1<F(5,4)
    assert F(2)/F('2.118')<F('.9445')
    assert F('1.018')**512>8192 and F('1.018')*F('.9445')<F('.962')
    assert F('.962')**20<F(1,2)
    print(json.dumps(dict(status='PASS',physical_flips=8,one_level_Brent=Brent,
                          exact_bank_tests=ct+1,per_entry_mean_operator='1+sqrt(5)/2',
                          full_mean_injective=4,full_partial_transpose_row_sum=16,
                          conditional_contracted_mean_orientations_checked=8,
                          per_entry_gram_mean_bound=4,full_mean_gram_max_row_sums=[14,8],
                          exact_even_moment_degree=512),indent=2))
if __name__=='__main__':main()
