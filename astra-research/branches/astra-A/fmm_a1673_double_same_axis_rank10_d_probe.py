"""Test exact exceptional d after projecting L and d in the SAME mode (7×9×9)."""
from pathlib import Path
import itertools as it,json,random,collections as co
import sympy as sp
from flint import fmpq as Q,fmpq_mat as Mat,fmpq_mpoly_ctx
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1631_double_L_full_wedge_balanced_bidegree import det
from fmm_a1634_exact_double_L_two_pivot_transport import nu,ri,fq
def make(h):
 H=exact();d=json.loads(Path('FMM-A1620-ranktwo-ratio-arrangement-replay-result.json').read_text())[h]
 A=Mat([list(map(Q,d['common_triple_direction']))]);P=Mat(nu(A))
 ax=[h,(h+1)%3,(h+2)%3]
 M=[Mat([[int(H.get(tuple((k,i,j)[ax.index(a)]for a in range(3)),0))for j in range(9)]for i in range(9)])for k in range(8)]
 W=[sum((u*m for u,m in zip(w,M)),Mat(9,9))for w in P.tolist()]
 return W,P
def main():
 rr=random.Random(6324237);n=9;z=7;k0=2
 C=fmpq_mpoly_ctx.get(tuple('x'+str(i)for i in range(z)));X=C.gens()
 O=[]
 for h in range(3):
  W,P=make(h);hits=[];typ=co.Counter()
  def at(v,W,n):return sum((a*m for a,m in zip(v,W)),Mat(n,n))
  for j in range(80):
    f,u,v=[[rr.randint(-2,2)for _ in range(z)]for _ in range(3)]
    N=at(f,W,n)
    if not N.det():continue
    G=N.inv();S=[M*G for M in W];A=at(u,S,n);B=at(v,S,n);K=A*B-B*A
    cs=ri(K)
    if len(cs)>k0:
       hits.append(dict(f=f,u=u,v=v,rank=len(cs)));break
    if len(cs)!=k0:continue
    rs=ri(Mat([[K[j,i]for j in range(n)]for i in cs]))
    def cut(M):return Mat([[M[i,j]for j in cs]for i in rs])
    def probe(A):
       W0=[cut(A*M-M*A)for M in S]
       p=det([[sum(M[i,j]*x for M,x in zip(W0,X))for j in range(k0)]for i in range(k0)],C)
       L=p.factor()[1];typ[tuple((int(x.total_degree()),t)for x,t in L)]+=1
       if len(L)!=2 or any(x.total_degree()!=1 or t!=1 for x,t in L):return None
       forms=[]
       for x,t in L:forms.append([x.to_dict().get(tuple(int(i==j)for j in range(z)),Q(0))for i in range(z)])
       rn=[]
       for k,x in enumerate(forms):
          y=nu(Mat([x]));P0=[];Q0=[]
          for _ in range(8):
             v0=[rr.randint(-2,2)for _ in y];s=[sum(a*b for a,b in zip(v0,w))for w in zip(*y)]
             if not sum(a*b for a,b in zip(forms[1-k],s)):continue
             M0=at(s,W0,k0)
             if M0.rank()!=1:continue
             P0+=nu(M0.transpose());Q0+=nu(M0)
          if not P0:return None
          rn.append([P0,Q0])
       out=[]
       for i0 in range(2):
          a=nu(Mat(rn[i0][0]));b=nu(Mat(rn[1-i0][1]))
          if len(a)==len(b)==1:out.append([a,b])
       return out
    P0,Q0=probe(A),probe(B)
    if P0 is None or Q0 is None:continue
    tests=[(Mat(t[0]+u[0]).rank(),Mat(t[1]+u[1]).rank())for t,u in it.product(P0,Q0)]
    print(h,j,'counts',len(P0),len(Q0),'pairs',tests,flush=True)
    if not any(x==y==2 for x,y in tests):
       hits.append(dict(f=f,u=u,v=v,counts=[len(P0),len(Q0)],pairs=tests));break
  print('axis',h,'types',dict(typ),'hit',bool(hits),flush=True)
  O.append(dict(h=h,hits=hits))
 with Path('FMM-A1673-double-same-axis-rank10-d-probe.json').open('x')as file:json.dump(O,file)
if __name__=='__main__':main()
