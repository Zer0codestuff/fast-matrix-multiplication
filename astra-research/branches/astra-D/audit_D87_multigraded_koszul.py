"""Blockwise Koszul flattenings on B or C of the projected high-band tensor."""
from collections import Counter
from itertools import product,combinations,combinations_with_replacement
from functools import lru_cache as memo
from math import comb,factorial,lcm
import json,time,sys
from flint import nmod_mat
from audit_D86_koszul_channel_cuts import D,sub,J,r,n

@memo(None)
def basis(s,g):
    return [sum(1<<(s*t+i)for t,U in enumerate(V)for i in U)for V in product(*(tuple(combinations(range(s),h))for h in g))]
@memo(None)
def charts(s,v,k):
    blocks=[]
    for g in combinations_with_replacement(range(s+1),r):
        if sum(g)!=k+1:continue
        sizes=Counter(g);orb=factorial(r)
        for t in sizes.values():orb//=factorial(t)
        R=basis(s,g);R0={u:i for i,u in enumerate(R)};C=[];entries=[]
        for t,j in enumerate(g):
            if not j:continue
            u=list(g);u[t]-=1
            L=basis(s,tuple(u))
            for z in L:
                q0=len(C);C.append(t)
                for i in range(s):
                    b=1<<(s*t+i)
                    if z&b:continue
                    sg=(-1)**((z&(b-1)).bit_count())
                    entries.append((R0[z|b],q0,i,sg))
        blocks.append((orb,len(R),len(C)*v,entries))
    assert sum(o*a for o,a,c,E in blocks)==comb(s*r,k+1)
    assert sum(o*c for o,a,c,E in blocks)==v*r*comb(s*r,k)-(v*r*comb(s*(r-1),k-s) if k>=s else 0)
    return blocks

def gradrank(Q,s,v,p,prime,cap):
    A=charts(s,v,p);ans=0;seen=[];d=len(Q)
    for mult,n0,c,E in A:
        rows=d*n0;cols=c
        # A leading minor still rigorously lower-bounds the full rank; keep
        # machine footprint bounded on rare large multidegree blocks.
        rt,ct=min(rows,cap),min(cols,cap);a=[0]*(rt*ct)
        for i,j,u,sg in E:
            for z,V in enumerate(Q):
                w=i*d+z
                if w>=rt:break
                for k in range(v):
                    h=j*v+k
                    if h>=ct:break
                    q=V[4*u+k]if s==2 else V[4*k+u]
                    if q:a[w*ct+h]=sg*q
        rank=nmod_mat(rt,ct,a,prime).rank();ans+=mult*rank;seen.append((mult,rows,cols,rt,ct,rank))
    return ans,seen

def fullrank(Q,s,v,p,P):
    # Independent reference checking all dimensions without exploiting symmetry.
    d=len(Q);T=s*r;R=list(combinations(range(T),p+1));S=list(combinations(range(T),p));L={u:i for i,u in enumerate(R)};c=len(S)*v*r;n0=len(R)*d;A=[0]*(n0*c)
    for j,w in enumerate(S):
        for u in range(T):
            if u in w:continue
            t,i=divmod(u,s);g=(-1)**sum(x<u for x in w);k=L[tuple(sorted((*w,u)))]
            for a,x in enumerate(Q):
                for b in range(v):
                    z=x[4*i+b]if s==2 else x[4*b+i]
                    if z:A[(k*d+a)*c+j*v*r+t*v+b]=g*z
    return nmod_mat(n0,c,A,P).rank()

def run():
    t=time.time();base=D/'audit_D86_koszul_channel_cuts_result.json';J0=json.loads(base.read_text())if base.exists()else J
    C={int(x):int(y)for x,y in J0['constraints']};D0=C.copy();results=[];F=Counter();calls=0;check=0
    for s,v in [(2,4),(4,2)]:
        Q=[[int(z==(x+4)%8)for z in range(8)]for x in range(4)]
        for p in (0,1,2):
            assert gradrank(Q,s,v,p,1009,800)[0]==fullrank(Q,s,v,p,1009);check+=1
    for mask,old in sorted(C.items(),key=lambda z:(-int(z[0]).bit_count(),z[0])):
        H,Q0,m=sub(mask);d=len(Q0)
        if not d:continue
        best=D0.get(m,0);rec=None
        for s,v in [(2,4),(4,2)]:
          W=s*r
          for p in range(W):
              den=comb(W-1,p);mx=min(d*comb(W,p+1),v*r*comb(W,p))
              if (mx+den-1)//den<=best:continue
              P=charts(s,v,p)
              mx=sum(o*min(a*d,c,300)for o,a,c,E in P)
              if (mx+den-1)//den<=best:continue
              q,L=gradrank(Q0,s,v,p,1009,300);calls+=1
              x=(q+den-1)//den
              if x>best:best=x;rec=(s,p,q,den,L)
        if rec:
          D0[m]=best;F[(d,old,best)]+=1
          results.append(dict(mask=m,old=C.get(m,0),now=best,d=d,mode='C'if rec[0]==2 else'B',degree=rec[1],rank_mod_1009=rec[2],rank_one_max=rec[3],block_shape_rank=rec[4],integral_quotient_basis=Q0))
    O=dict(old=len(C),new=len(D0),new_or_stronger_masks=sum(v>C.get(m,0)for m,v in D0.items()),checks_against_full_direct=check,rank_calls=calls,hist=[(list(k),v)for k,v in F.items()],results=results,constraints=sorted(D0.items()),seconds=time.time()-t)
    (D/'audit_D87_multigraded_koszul_result.json').write_text(json.dumps(O,separators=(',',':'))+'\n');print({k:v for k,v in O.items()if k not in ('constraints','results')},flush=True)
if __name__=='__main__':run()
