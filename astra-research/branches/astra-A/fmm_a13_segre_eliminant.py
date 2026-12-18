"""Small determinantal eliminants for continuous four-product Segre exchange families."""
from fmm_a10_four_segre import *
from fmm_a06_quotient_flip import Elim,sparse
from fmm_a08_two_flip_certificate import moddict
from itertools import permutations

def trim(x):
    L=list(x)
    while L and not L[-1]:L.pop()
    return tuple(L)
def pmul(a,b,p=None):
    if not a or not b:return ()
    w=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
      for j,y in enumerate(b):w[i+j]+=x*y
    if p:w=[z%p for z in w]
    return trim(w)
def padd(a,b,c=1,p=None):
    w=[0]*max(len(a),len(b))
    for j,x in enumerate(a):w[j]+=x
    for j,x in enumerate(b):w[j]+=c*x
    if p:w=[z%p for z in w]
    return trim(w)
def rem(a,b):
    v=list(a);g=pow(b[-1],-1,P)
    while v and len(v)>=len(b):
       q=v[-1]*g%P;d=len(v)-len(b)
       for i,x in enumerate(b):v[i+d]=(v[i+d]-q*x)%P
       v=list(trim(v))
    return tuple(v)
def pgcd(a,b):
    while b:a,b=b,rem(a,b)
    return pmul(a,(pow(a[-1],-1,P),),P) if a else ()
def roots_coeffs(vec):
    assert vec
    t=list(vec)
    while t and not t[-1]:t.pop()
    return t

def addto(out,z,c):
    for i,w in z.items():
       x=out.get(i,0)+c*w
       if x:out[i]=x
       elif i in out:del out[i]
def vvalue(A,c):
    out={}
    for i,z in enumerate(A):addto(out,z,c**i)
    return out
def saturate(A,invalid):
    while A and not A[-1]:A.pop()
    for c in invalid:
       while len(A)>=2 and not vvalue(A,c):
          Q=[{} for _ in range(len(A)-1)]
          for i in range(len(Q)-1,-1,-1):
             Q[i]=dict(A[i+1])
             if i+1<len(Q):addto(Q[i],Q[i+1],c)
          A=Q
    return A

def family(T,k,ids,pivot):
    i,j=(k+1)%3,(k+2)%3
    B=[T[r][i] for r in ids];C=[T[r][j] for r in ids]
    rb,_=abrank(B);rc,_=abrank(C)
    assert sorted((rb,rc))==[2,3]
    if rb==3:B,C=C,B;i,j=j,i
    a,b=ij_basis(B);h=[coeff2(a,b,v) for v in B];q=model(C)[0]
    z=[j for j,x in enumerate(q) if not x]
    A=[T[r][k] for r in ids]
    cnew=[{} for _ in range(4)]
    if not z:
       l=[trim(w) for w in h];invalid=sorted({-x/y for x,y in h if y})
       bnew=[sparse(b),sparse(sc(a,-1))]
       for i0 in range(4):
          w=(q[i0]*h[i0][1],)
          for j0 in range(4):
             if i0!=j0:w=pmul(w,l[j0])
          for j0,t in enumerate(w):addto(cnew[j0],sparse(C[i0]),t)
       assert not cnew[-1];cnew.pop()
       mac={}
       for j0 in range(4):
          if j0==pivot:continue
          mac[j0]=[sparse(add(A[j0],A[pivot],q[pivot]*h[j0][d],-q[j0]*h[pivot][d])) for d in range(2)]
    elif len(z)==1:
       u,v=h[z[0]];l=(-v,u)
       bnew=[sparse(add(a,b,-l[1],l[0]))]
       char=1 if l[0] else 0
       den=l[0] if char==1 else -l[1]
       g=[(q[i]/ip(l,h[i]),F(0)) if q[i] else (F(0),F(1)) for i in range(4)]
       for i0 in range(4):
          for j0,t in enumerate(g[i0]):
             addto(cnew[j0],sparse(C[i0]),t*h[i0][char]/den)
       cnew=cnew[:2];invalid=[F(0)];mac={}
       for j0 in range(4):
          if j0!=pivot:mac[j0]=[sparse(add(A[j0],A[pivot],g[pivot][d],-g[j0][d])) for d in range(2)]
    else:return
    def inflate(w,n):return tuple(w.get(i,F(0)) for i in range(n))
    out={}
    for r,adj,nb in [(j,i,bnew),(i,j,cnew)]:
       # Projection ignores r and includes k and adj; use cyclic coordinate order.
       seq=[]
       for t,x in enumerate(ids):
          left=mac[t] if t!=pivot else [sparse(A[t])]
          right=[sparse(T[x][adj])] if t!=pivot else nb
          l0=[inflate(w,len(T[x][k])) for w in left]
          r0=[inflate(w,len(T[x][adj])) for w in right]
          z=[{} for _ in range(len(l0)+len(r0)-1)]
          for u,c in enumerate(l0):
             for v,d in enumerate(r0):
                addto(z[u+v],tensor(c,d) if (r+1)%3==k else tensor(d,c),1)
          seq.append(saturate(z,invalid))
       out[r]=seq
    return out,invalid

def evaluate(cc,l):
   v={}
   for t,e in enumerate(cc):
     a=pow(l,t,P)
     for i,x in e.items():
       v[i]=(v.get(i,0)+a*x)%P
   return {i:x for i,x in v.items() if x}

def rowpick(M):
   sel={}
   for v in M:
     for i,w in sel.items():
        p=v.get(i)
        if p:
           for j,q in w.items():
              x=(v.get(j,0)-p*q)%P
              if x:v[j]=x
              elif j in v:del v[j]
     if not v:return
     i=min(v);g=pow(v[i],-1,P)
     sel[i]={j:x*g%P for j,x in v.items()}
   return tuple(sel)

PERMS=[(p,(-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))) for p in permutations(range(4))]
def minor_poly(C,rows):
    z=()
    for pi,sign in PERMS:
       y=(1,)
       for j,r in enumerate(rows):
          y=pmul(y,trim(x.get(r,0) for x in C[pi[j]]),P)
       z=padd(z,y,sign,P)
    return z

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('meta',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  S=json.loads(a.meta.read_bytes()); out=[]
  K={}
  for d in S['supports']:
    k=d['mode']; ids=tuple(d['ids'])
    for pivot in range(4):
      f=family(T,k,ids,pivot)
      if f is None:continue
      SP,invalid=f
      for r,Z in SP.items():
         if (r,ids) not in K:
           i,j=(r+1)%3,(r+2)%3
           H=Elim([moddict(tensor(x[i],x[j])) for t,x in enumerate(T) if t not in ids],P)
           K[r,ids]=H
         H=K[r,ids]
         C=[[H.reduce(moddict(w))[0] for w in u] for u in Z]
         g=(); rr=set(); deg=-1; maxdeg=sum(len(c)-1 for c in Z)
         for x in [*range(21),-1,-2,-3,-5,-9,-11,123,993]:
            row=rowpick([evaluate(c,x) for c in C])
            if row is None or row in rr:continue
            rr.add(row);M=minor_poly(C,row)
            assert M
            deg=max(deg,len(M)-1)
            g=pgcd(g,M)
            if g==(1,) and deg==maxdeg:break
         state=('excluded_full_degree_unit_gcd' if g==(1,) and deg==maxdeg else
                'unresolved')
         ans=dict(mode=k,ids=ids,pivot=pivot,projection=r,gcd=list(g),maxdeg=maxdeg,
                  degree_seen=deg,number_of_minors=len(rr),state=state,
                  invalid_parameters=list(map(str,invalid)))
         out.append(ans);print(ans,flush=True)
         assert time.monotonic()-start<a.seconds
  report=dict(format=shape,old_rank=len(T),prime=P,results=out,
              scope='Finite parameters for all one-dimensional four-product exchanges in the detected support census. Two-free-coordinate family not covered.')
  with a.out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
if __name__=='__main__':main()
