"""Exact choice of removed column correction terms by maximum coefficient envelope."""
from fractions import Fraction as F
from itertools import product
from math import lcm,prod
from pathlib import Path
import gzip,sys,json,time
from scout_E43_local_multicolor_pair import eliminate
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from merge_weighted_pairs_exact import load,read,norm

def run(path,K):
    start=time.monotonic();with_tags=path.with_name(path.name.removesuffix('.txt.gz')+'-tags.json');tags=json.loads(with_tags.read_text())
    with gzip.open(path,'rt')as f:S,n=load(f);T=tuple(read(l)for l in f)
    width=S[0]*S[2];d=(max(S)-1)//2;G=[];used=set()
    for h in K:
        I=[i for i,(k,V,z)in enumerate(tags) if k=='column' and z==5 and V[0]==h and V[1]not in K];used.update(I);V={i:dict(T[i][1][2])for i in I};r,R=eliminate(V);assert r==len(I)-1 and len(R)==1
        i0,q=R[0];B=norm(T[i0][1][1])[0];W={i:T[i][0]*norm(T[i][1][1])[1]for i in I};sample=[]
        for anchor in I:
            if anchor not in q:continue
            X=[F(0)]*width
            for i in I:
                if i==anchor:continue
                A={k:W[i]*w for k,w in T[i][1][0]};w=W[anchor]*q.get(i,0)/q[anchor]
                for j,v in T[anchor][1][0]:A[j]=A.get(j,F(0))-w*v
                z=sum(map(abs,A.values()))*sum(abs(x)for j,x in B)
                for y,c in T[i][1][2]:X[y]+=z*abs(c)
            sample.append((tags[anchor][1][1],X))
        G.append(sample)
    base=[F(0)]*width
    for i,(w,(A,B,C)) in enumerate(T):
        if i in used:continue
        q=abs(w)*sum(abs(v)for j,v in A)*sum(abs(v)for j,v in B)
        for j,z in C:base[j]+=q*abs(z)
    D=lcm(*(w.denominator for w in base),*(w.denominator for L in G for t,V in L for w in V));B=[int(w*D)for w in base];A=[[(t,[int(x*D)for x in V])for t,V in L]for L in G]
    def evaluate(J):
        X=B[:]
        for j,idx in enumerate(J):
            X=[x+y for x,y in zip(X,A[j][idx][1],strict=True)]
        return max(X),sum(X),X
    initial=tuple(next(i for i,(w,V)in enumerate(L) if w==d)for L in A);best=evaluate(initial),initial
    if prod(map(len,A))<=10000:
        algorithm='exhaustive';tested=0
        for J in product(*[range(len(L))for L in A]):
            X=evaluate(J);tested+=1
            if X[:2]<best[0][:2]:best=X,J
    else:
        algorithm='coordinate descent, no optimum claim';tested=0
        for _ in range(10):
            O=best[1]
            for i in range(len(A)):
                for j in range(len(A[i])):
                    J=list(best[1]);J[i]=j;J=tuple(J);X=evaluate(J);tested+=1
                    if X[:2]<best[0][:2]:best=X,J
            if best[1]==O:break
    old=evaluate(initial);x1,J=best;out=dict(shape=S,n=n,metric='exact maximum over output positions of sum absolute rank-one coefficient contributions; no floating runtime or rounding guarantee',chosen_anchors=[A[i][j][0] for i,j in enumerate(J)],old_anchor=[d]*len(K),K=K,gray_algorithm=algorithm,tested=tested,old_max=str(F(old[0],D)),best_max=str(F(x1[0],D)),old_sum=str(F(old[1],D)),best_sum=str(F(x1[1],D)),time=time.monotonic()-start)
    (HERE/f'B-E51-COLUMN-AGGREGATE-GROWTH-{"x".join(map(str,S))}.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
