"""Public 34-product no-transfer comparator with exact all-coordinate two-width and optimal grouping."""
from itertools import product,permutations,combinations
from collections import defaultdict,Counter
from fractions import Fraction as F
import json,time,sys,subprocess
from sympy import Matrix,eye
from audit_D38_multilevel_outer_flags import flags
from audit_E_F03_common_factor import E,D,extract
from audit_D65_joint_all_axes_coordinate_descent import prices
S='known/section5/2x4x5-r34-perminov_ZT-ddb4fcf.json';O=(2,4,5);Z,sha=extract(S,O)

def oriented(perm):
  P=tuple(O[i]for i in perm);R=[]
  for U in Z:
      R.append(tuple(U[i] if (i+1)%3==j else {(b,a):v for (a,b),v in U[j].items()} for i,j in zip(perm,perm[1:]+perm[:1],strict=True)))
  G=[]
  for j in range(3):
      groups=defaultdict(list)
      for i,R0 in enumerate(R):
          M=R0[j];w=M[min(M)];groups[tuple(sorted((p,F(x,w))for p,x in M.items()))].append(i)
      for I in groups.values():
          for l in range(2,len(I)+1):G.extend(((j+2)%3,tuple(h),sum(1<<p for p in h))for h in combinations(I,l))
  components=[]
  for i,(_,_,v)in enumerate(G):
      L=[h for h,(w,I)in enumerate(components)if w&v];M=[i];V=v
      for j in reversed(L):
          w,I=components.pop(j);M+=I;V|=w
      components.append((V,sorted(M)))
  assert all(not (x&y) for i,(x,_) in enumerate(components)for y,_ in components[:i])
  sections=[]
  def independent(T,L,h,v):
      if h==len(T):L.append(v);return
      independent(T,L,h+1,v);i=T[h];m=G[i][2]
      if all(not (m&G[j][2])for j in v):independent(T,L,h+1,v+[i])
  for v,k in components:
     C=[];independent(k,C,0,[]);sections.append(C);
  U=[[(sum(1<<i for i in {a for a,b in T[k]}),sum(1<<i for i in {b for a,b in T[(k-1)%3]}))for k in range(3)]for T in R]
  return P,U,G,sections,R
def atlas(R,P,j,k):
    jf=D/f"D88-flag-atlas-2x4x5-axis{j}-hi{k}.json"
    if jf.exists():return json.loads(jf.read_text())
    K=[tuple(Matrix(P[e],P[(e+1)%3],lambda a,b:U[e].get((a,b),0))for e in range(3))for U in R];R0,stats=flags(K,j,(k,));jf.write_text(json.dumps(R0,separators=(',',':'))+"\n");print('outer axis',j,k,'paired',len(R0),flush=True);return R0

def widths(P0,outr,j,n,perm):
    p=P0[j];out={};allm=(1<<len(Z))-1
    def add(l,h,m,G,k):out.setdefault((l,h,m),(G,k))
    if n%p==0:add(n//p,n//p,allm,[[int(i==k)for i in range(p)]for k in range(p)],p)
    for k in range(1,p):
        v0=[]
        for v in range(max(1,n//p-1),n//p+1):
            t=n-v*(p-k)
            if t%k or not (v<t//k<=((n+p-1)//p+1)):continue
            v0.append((v,t//k))
        if not v0:continue
        R0=atlas(Z,O,perm[j],k)
        if sum(perm[a]>perm[b]for a in range(3)for b in range(a+1,3))%2:R0=[(m,[[str(v)for v in R]for R in Matrix(G).inv().T.tolist()])for m,G in R0]
        for v,t in v0:
            for (m,),G in R0:add(v,t,allm^m,G,k)
    H=sorted(out,key=lambda Q:(Q[0]*len(Z)+(Q[1]-Q[0])*Q[2].bit_count(),Q))
    Cm=[{}for _ in Z]
    for i,(l,h,m) in enumerate(H):
        for j,c in enumerate(Cm):
            u=h if m>>j&1 else l;c[u]=c.get(u,0)|(1<<i)
    for j,c in enumerate(Cm):
        y=0
        for w in sorted(c):y|=c[w];c[w]=y
    active=0;R=[]
    for i,(l,h,m)in enumerate(H):
        A=active
        for j,c in enumerate(Cm):
            A &= c[h if m>>j&1 else l]
            if not A:break
        if A:continue
        active|=1<<i;G,k=out[l,h,m];R.append((l,h,m,G,k))
    print("width control opts",len(H),"Pareto",len(R),flush=True)
    return R
def run(C):
    PP=' '.join(str(prices[k])for k in sorted(prices));Ans=[]
    for pi in permutations(range(3)):
        R,U,G,Z,T0=oriented(pi);W=[widths(R,T0,j,n,pi)for j,n in enumerate(C)];H=[ [int(bool(m>>i&1)) for i in range(len(T0))] for j in range(3) for lo,hi,m,mat,k0 in W[j] ];
        v=['96 34 '+ ' '.join(map(str,(*map(len,W),len(G),len(Z)))) ,PP]+[' '.join(map(str,(lo,hi,*h)))for (lo,hi,m,mat,k0),h in zip((u for z in W for u in z),H,strict=True)]+[' '.join(map(str,(a,len(x),*x)))for a,x,m in G]+[' '.join(map(str,(len(C),*(q for k in C for q in (len(k),*k)))))for C in Z]
        s=subprocess.check_output([D/'audit_D83_F50_exact_control.run'],input='\n'.join(v)+'\n',text=True).split();n,*w=map(int,s[:4]);T=[W[j][w[j]]for j in range(3)];S0=[[hi]*k0+[lo]*(R[j]-k0)for j,(lo,hi,m,G0,k0)in enumerate(T)];R0=[tuple(hi if m>>i&1 else lo for (lo,hi,m,G0,k0) in T)for i in range(len(T0))];L=[];base=sum(prices[tuple(sorted(z))]for z in R0);done=set()
        for z in map(int,s[4:]):
          j,t,_=G[z];X=[R0[i]for i in t];q=tuple(sum(h)if k==j else max(h)for k,h in enumerate(zip(*X,strict=True)));v=sum(prices[tuple(sorted(x))]for x in X)-prices[tuple(sorted(q))];assert not done.intersection(t);done.update(t);L.append((j,t,q,v))
        assert n==base-sum(v for j,t,q,v in L)
        W0=dict(orientation=C,outer=R,outer_permutation=pi,gauges=[x[3]for x in T],rank=n,unmerged=base,partitions=S0,grouped=L,cells=__import__('math').prod(map(len,W)),components=list(map(len,Z)));Ans.append(W0);print(W0,flush=True)
    return dict(shape=C,best=min(Ans,key=lambda w:w['rank']),charts=Ans)
if __name__=='__main__':
    t=time.time();Ans=[];dims=O
    for s in sys.argv[1:]:
       C=tuple(map(int,s.split(',')));Ans.append(run(C));(D/'audit_D88_F50_gauged_balanced_control_result.json').write_text(json.dumps(dict(source=S,source_sha=sha,exact_outer_coefficients=(2*4*5)**2,scope='all near-balanced two-level widths (minimum at least floor(n/p)-1, maximum at most ceil(n/p)+1) for each axis, all independently paired rational flags, and every outer orientation, plus exhaustive disjoint groups of all proportional factor classes',branches=Ans,seconds=time.time()-t),indent=2)+'\n')
