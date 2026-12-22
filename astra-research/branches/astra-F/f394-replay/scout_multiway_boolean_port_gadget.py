from pathlib import Path
from itertools import product,combinations
import random,json
MUL=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
INV=(0,1,3,2)
def R(A,varcount,solve=False):
    a=[list(z) for z in A];n=len(a);i=0
    piv=[]
    for j in range(varcount):
        z=next((k for k in range(i,n) if a[k][j]),None)
        if z is None:continue
        a[i],a[z]=a[z],a[i]
        a[i]=[MUL[x][INV[a[i][j]]] for x in a[i]]
        for k in range(n):
            if k!=i and a[k][j]:
                m=MUL[a[k][j]];a[k]=[x^m[y] for x,y in zip(a[k],a[i])]
        piv.append(j);i+=1
        if i==n:break
    if solve:
        if any(a[k][-1] for k in range(i,n)):return i,None
        z=[0]*varcount
        for k,j in enumerate(piv):z[j]=a[k][-1]
        return i,z
    return i
def profile(A,u):
    n=len(u);best=[n+1]*(5);wit=[None]*5;best[4]=n
    for ds in product(range(5),repeat=n):
        S=[i for i in range(n)if ds[i]<4];d=n-len(S)
        if d>=max(best):continue
        X=[[ds[i] if i==j else A[i][j] for j in S]for i in S]
        k=len(S)
        if not any(u[i] for i in S):
            a=d+R(X,k)
            if a<best[4]:best[4]=a;wit[4]=ds
            continue
        i=next(i for i,v in enumerate(S) if u[v])
        T=[j for j in range(k) if j!=i]
        Z=[[X[j][l]^MUL[u[S[j]]][X[i][l]]^MUL[u[S[l]]][X[j][i]]^MUL[u[S[l]]&u[S[j]]][X[i][i]]
                    for l in T]for j in T]
        h=[X[i][j]^MUL[u[S[j]]][X[i][i]] for j in T]
        r,y=R([row+[x]for row,x in zip(Z,h)],k-1,True)
        if y is None:
            a=d+r+2;j=4
        else:
            j=X[i][i]
            for z,x in zip(y,h):j^=MUL[z][x]
            a=d+r
        if a<best[j]:best[j]=a;wit[j]=ds
    return best,wit

def graph(n,key):
    A=[[0]*n for _ in range(n)]
    for x,(i,j) in zip(key,combinations(range(n),2)):A[i][j]=A[j][i]=x
    return A
def main():
    r=random.Random(3947);counter=0
    for n in range(3,8):
        if n<5:pa=product(range(2),repeat=n*(n-1)//2)
        else:pa=([r.randrange(2) for _ in range(n*(n-1)//2)]for a in range(100 if n<7 else 30))
        for key in pa:
            A=graph(n,key)
            for s in range(2,n+1):
                u=[1]*s+[0]*(n-s)
                row,wit=profile(A,u);counter+=1
                if row[0]==row[1] and min(row[2:4])>row[0] and row[4]>=row[0]+1:
                    if row[4]==row[0]+1: return dict(result='CANDIDATE_F4_ONLY',n=n,u=u,A=A,profile=row,witness=wit,scouted=counter)
    return dict(result='NO_F4_CANDIDATE_WITHIN_BATCH',scouted=counter)
X=main()
Path(__file__).with_name('boolean_port_scout.json').write_text(json.dumps(X,indent=2)+'\n');print(json.dumps(X))

