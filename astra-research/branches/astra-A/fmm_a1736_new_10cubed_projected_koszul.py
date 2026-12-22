"""Dense finite-field projections of the actual rational 10^3 cores."""
from pathlib import Path
import collections as co,itertools as it,math,random,json,time
from flint import nmod_mat as M
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact
P=1009
def qp(z):return z.numerator*pow(z.denominator,-1,P)%P
def transform(T,h,m,C):
 a,b=(h+1)%3,(h+2)%3;L=[co.defaultdict(int)for _ in range(m)]
 for (i,j,k),v in T.items():
    t=(i,j,k);v=qp(v)
    for x,F in enumerate(C):
       n=v*F[t[h]]%P
       if n:L[x][t[a],t[b]]=(L[x][t[a],t[b]]+n)%P
 return L
def K(L,p):
 m=len(L);A=list(it.combinations(range(m),p));B=list(it.combinations(range(m),p+1));D={I:i for i,I in enumerate(B)}
 X=M(len(B)*10,len(A)*10,P)
 for j,I in enumerate(A):
    for k,W in enumerate(L):
       if k in I:continue
       i=D[tuple(sorted((*I,k)))];s=(-1)**sum(t<k for t in I)
       for (a,b),v in W.items():X[i*10+b,j*10+a]+=s*v
 return X.rank()
def main():
 G=json.loads(Path('FMM-A1734-two-plus-distinct-constructive-core-prescreen-result.json').read_text())['open']
 _,S=read('FMM-A1725-six-reciprocal-contacts-t1-r153.json')
 F=[];rr=random.Random(1736);t0=time.monotonic()
 for X in G:
    I=X['I'];T,d=compact(tensor([S[i]for i in I]));R=[];hit=False
    for m in (5,7,9,10):
       p=m//2 if m<10 else 4;cc=math.comb(m-1,p)
       up=0;z=None;cnt=0
       for h in range(3):
          for j in range(2 if m<9 else 1):
             C=[[rr.randint(-2,2)for _ in range(10)]for _ in range(m)]if m<10 else [[int(i==j)for j in range(10)]for i in range(10)]
             r=K(transform(T,h,m,C),p);cnt+=1
             if r>up:up=r;z=dict(h=h,C=C,rank=r)
             if r>13*cc:hit=True;break
          if hit:break
       R.append(dict(m=m,p=p,best=up,per=cc,hit=z,trials=cnt))
       print(I[0],m,p,up,cc,'seconds',round(time.monotonic()-t0,1),flush=True)
       if hit or time.monotonic()-t0>94:break
    F.append(dict(I=I,scans=R))
    if time.monotonic()-t0>94:break
 with Path('FMM-A1736-new-10cubed-projected-koszul-result.json').open('x')as file:json.dump(F,file,indent=2)
if __name__=='__main__':main()
