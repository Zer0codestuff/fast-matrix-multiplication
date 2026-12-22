"""Sharp rational saturation from every raw reciprocal interaction start.
Use exact normal forms with GF(3) bitplane certificates of noncontact."""
from pathlib import Path
import collections as co,itertools as it,time,json
from flint import fmpq as Q,fmpq_mat as M
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots
def file(x):return json.loads(Path(x).read_text())
U=(1<<36)-1
def bit3(v):
 a=b=0
 for i,z in enumerate(v):
    q=int(z.numerator)*pow(int(z.denominator),-1,3)%3
    if q==1:a|=1<<i
    if q==2:b|=1<<i
 return a,b
def add3(x,y):
 a,b=x;c,d=y;za=U^(a|b);zc=U^(c|d)
 return (za&c)|(a&zc)|(b&d),(za&d)|(b&zc)|(a&c)
def sub3(x,y):return add3(x,y[::-1])
def reduce3(x,B):
 for j,y in B:
    if x[0]&j:x=sub3(x,y)
    elif x[1]&j:x=add3(x,y)
 return x
def independent3(V,G,n):
 H={}
 for x in V:
    x=reduce3(x,G)
    while x[0]|x[1]:
       j=(x[0]|x[1])&-(x[0]|x[1])
       if j not in H:
          H[j]=x if x[0]&j else x[::-1];break
       x=sub3(x,H[j])if x[0]&j else add3(x,H[j])
    else:return False
 return len(H)==n
def directrank(X,R,G):
 W=[]
 for u in X:
    w=u.copy()
    for k,j in enumerate(G):
       if w[j]:
          a=w[j];w=[b-a*c for b,c in zip(w,R[k])]
    W.append(w)
 return M(W).rank()
def main():
 t0=time.monotonic();_,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 P=file('FMM-A1725-reciprocal-transfer-actual-contact-packets-result.json')[0]['packet']
 R=file('FMM-A1730-reciprocal-seed-two-plus-starts-result.json')['raw']
 N=len(P)
 Q0=[];Q3=[]
 for I in P:
    X=[list(pivots(S[i][h]for i in I).values())for h in range(3)]
    Y=[[[Q(str(W.get(i,0)))for i in range(36)]for W in Z]for Z in X]
    Q0.append(Y)
    Q3.append([[bit3(w)for w in V]for V in Y])
 dims=[[len(q)for q in W]for W in Q0]
 memo={};res=co.defaultdict(list);stats=co.Counter();complete=0
 def shape(J):
    rows=[list(it.chain.from_iterable(Q0[i][h]for i in J))for h in range(3)]
    C=[]
    for h in range(3):
       X,k=M(rows[h]).rref();X=X.tolist()[:k]
       p=[next(i for i,v in enumerate(w)if v)for w in X]
       t=[(1<<j,bit3(w))for j,w in zip(p,X)] if all(int(z.denominator)%3 for w in X for z in w) else None
       C.append((X,p,t))
    return C
 for i,(V,L) in enumerate(sorted(R,key=lambda z:(-len(z[0]),z[0]))):
    W=tuple(V);T=[]
    while W not in memo:
       if len(W)==N:memo[W]=W;break
       T.append(W);C=shape(W);B=set(W)
       for k in range(N):
          if k in B:continue
          for h in range(3):
             X,p,F=C[h];r=len(p)
             if r==36:B.add(k);break
             if F is not None and independent3(Q3[k][h],F,dims[k][h]):continue
             stats['Q_fallback']+=1
             if directrank(Q0[k][h],X,p)<dims[k][h]:B.add(k);break
       K=tuple(sorted(B))
       if K==W:memo[W]=W;break
       W=K
    J=memo[W]
    for w in T:memo[w]=J
    res[J].append([V,L])
    complete+=1
    if i%1500==1499:print('raw',i+1,'distinct exact',len(res),'max',max(map(len,res)),'sec',round(time.monotonic()-t0,1),dict(stats),flush=True)
    if time.monotonic()-t0>133:break
 print('done',complete,'exact',len(res),'full roots',len(res.get(tuple(range(N)),[])),'sec',round(time.monotonic()-t0,1),flush=True)
 with Path('FMM-A1759-sharp-rational-two-plus-frontier-result.json').open('x')as f:json.dump(dict(complete=complete,total=len(R),closures=[[I,len(L),L[0]]for I,L in res.items()],full=res.get(tuple(range(N)),[]),stats=stats),f,indent=2)
if __name__=='__main__':main()
