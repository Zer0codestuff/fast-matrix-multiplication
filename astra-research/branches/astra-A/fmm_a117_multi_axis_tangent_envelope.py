"""One-varied-factor per dirty slot: multi-axis tangent envelope and explicit duals."""
from fmm_a76_quotient_rank_metric import *
def flat(q,D):return (q[0]*D[1]+q[1])*D[2]+q[2]
class Trit:
    def __init__(self):self.R={}
    @staticmethod
    def add(a,b):
        x,y=a;u,v=b;t=x|y;w=u|v
        return (x&~w)|(u&~t)|(y&v),(y&~w)|(v&~t)|(x&u)
    @staticmethod
    def enc(k):
        a,b=0,0
        for i,v in k:
            w=int(v%3)
            if w==1:a|=1<<i
            if w==2:b|=1<<i
        assert not a&b
        return a,b
    @staticmethod
    def dot(u,v):
        x,y=u;a,b=v
        return ((x&a).bit_count()+(y&b).bit_count()-(x&b).bit_count()-(y&a).bit_count())%3
    @staticmethod
    def dec(a,b):
        for k,r in ((1,a),(2,b)):
            while r:
                w=r&-r;yield w.bit_length()-1,k;r^=w
    def reduce(self,u):
        # leftmost pivot order, whether or not insertion pivot order is monotone.
        a,b=u;q=a|b
        while q:
            w=q&-q;j=w.bit_length()-1
            if j not in self.R:break
            x,y=self.R[j]
            a,b=self.add((a,b),(y,x) if a&w else (x,y));q=a|b
        return a,b
    def addbasis(self,u):
        a,b=self.reduce(u);q=a|b
        if not q:return False
        w=q&-q;j=w.bit_length()-1
        self.R[j]=(a,b) if a&w else (b,a)
        return True
    def witness(self,t):
        a,b=self.reduce(t);r=a|b;assert r
        q=(r&-r).bit_length()-1
        w=(1<<q,0)
        # Dual of row elimination; all pivots below/above q are admissible.
        for j,c in sorted(self.R.items(),reverse=True):
           k=self.dot(w,c)
           if k:w=self.add(w,(0,1<<j) if k==1 else (1<<j,0))
        assert self.dot(w,t)
        return w

def columns(D,V,power=1):
    for k in range(3):
       i,j=(k+1)%3,(k+2)%3
       for u in V:
          X=[(a,v%3) for a,v in enumerate(u[i]) if v%3]
          Y=[(b,v%3) for b,v in enumerate(u[j]) if v%3]
          for b0 in range(D[k]):
             R=[]
             for (a0,x),(a1,y) in product(X,Y):
                q=[0,0,0];q[k]=b0;q[i]=a0;q[j]=a1
                R.append((flat(q,D),x*y%3))
             yield (k,Trit.enc(R))
def solve(T,ids):
    U,A=mk_compact(T,ids);D=list(map(len,U));V=[]
    for i in ids:
        x=[coord(U[k],primitive(T[i][k])[0]) for k in range(3)]
        assert all(all(a.denominator==1 for a in v) for v in x)
        V.append(x)
    E=Trit();L=list(columns(D,V));stats=Counter()
    for k,l in L:
        if E.addbasis(l):stats[k]+=1
    t=Trit.enc((flat((i,j,k),D),A[i][j][k]) for i,j,k in product(*map(range,D)))
    u=E.reduce(t);proof=None
    if any(u):
        w=E.witness(t)
        assert all(E.dot(w,s)==0 for k,s in L)
        proof=dict(pairing=E.dot(w,t),dual=list(Trit.dec(*w)),residual_nnz=(u[0]|u[1]).bit_count())
    return dict(ids=ids,shape=D,ambient=prod(D),ordered_axis_rank_increments=stats,
                envelope_rank=len(E.R),target_in_envelope_mod3=not any(u),proof=proof)
def main():
  import sys
  src,pr,out=map(Path,sys.argv[1:]);sh,T=data(src);P=json.loads(pr.read_bytes());R=[]
  for ids in sorted(P['all_zero_sum_blocks'],key=len):
      Z=solve(T,ids);R.append(Z)
      print(len(ids),Z['shape'],Z['envelope_rank'],Z['target_in_envelope_mod3'],flush=True)
  with out.open('x') as q:json.dump(dict(format=sh,results=R,
    scope='All one-axis-per-original-slot modifications, by membership even in the larger summed multi-axis tangent envelope. Nonmembership has an explicit exact dual test.'),q,indent=2);q.write('\n')
if __name__=='__main__':
    from math import prod
    main()
