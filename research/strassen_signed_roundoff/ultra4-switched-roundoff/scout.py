"""Finite two-level switch search; ordinary 2x2x2 Strassen factors."""
from pathlib import Path
import sys
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parent/'ultra4-signed-roundoff'))
from signed import strassen,brent,suite,itertools,Q,math,json,gzip,gram,make,check,Qlist
from strassen_sharp import max_one

def kron(a,b):return [x*y for x in a for y in b]
def base():
    T,n=strassen();assert brent(T,n)==64
    U,V,W=T
    return T,[U,[[v[1],v[0],v[3],v[2]]for v in V],[[v[2],v[3],v[0],v[1]]for v in W]]
def bind(h):
    B,A=base();T=[[],[],[]]
    for i in range(7):
        C=A if h>>i&1 else B
        for j in range(7):
            for k in range(3):T[k].append(kron(B[k][i],C[k][j]))
    return T
def stats(T,kind=0):
    U,V,W=T;out=[];lim=[]
    for g in range(16):
        S=[]
        for k,M in enumerate((U,V)):
            Z=[]
            for a,b,w in zip(U,V,W):
                if not w[g]:continue
                q=Q(sum(map(abs,b)),sum(map(abs,a))) if kind else Q(1)
                Z.append((a,q) if k==0 else (b,1/q))
            G,Da,d=gram(Z,len(M[0]));y=make(G);check(G,y)
            S.append(Q(sum(y['diag']),d))
        E=sum(sum(map(abs,a))*sum(map(abs,b))*abs(w[g])for a,b,w in zip(U,V,W))
        out.append(S[0]*S[1]);lim.append(E)
    return max(out),max(lim)
def main():
    all=[]
    for h in range(128):
        T=bind(h)
        for k in range(2):
            z,peak=stats(T,k);all.append([h,k,Qlist(z),peak])
    all.sort(key=lambda t:(Q(*t[2]),t[3],t[0],t[1]))
    f=P/'scout.json'
    if '--verify' in sys.argv:assert json.loads(f.read_text())==all
    else:f.write_text(json.dumps(all,indent=2)+'\n')
    print(all[:12])
if __name__=='__main__':main()
