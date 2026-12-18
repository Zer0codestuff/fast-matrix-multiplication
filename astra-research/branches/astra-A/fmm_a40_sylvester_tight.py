"""Linear solve in reciprocal coordinates for tight Sylvester rank-one supports."""
from fmm_a38_small_support_lattice import *
from random import Random

def tight(B,C):
    s=len(B); KB=model(B);KC=model(C)
    assert len(KB)+len(KC)==s-1
    # row_B = ker(B) perp. Inclusion diag(x) ker(C) ⊂ row_B
    # is precisely tight Sylvester rank 1 for gamma_i=1/x_i.
    tests=[tuple(x*y for x,y in zip(u,v)) for u in KB for v in KC]
    A=list(zip(*tests))
    return model(A)

def rational_points(K,bound=250):
    if not K or any(not any(v) for v in zip(*K)):return
    ret=set();n=len(K[0])
    if len(K)==1:it=[(F(1),)]
    elif len(K)==2:it=[(F(0),F(1))]+[(F(1),F(i,j)) for j in (1,2,3,5,9) for i in range(-10,11)]
    else:
       rng=Random(5192);it=[tuple(F(rng.randint(-6,6)) for _ in K) for j in range(bound)]
    for v in it:
       x=mix(K,v)
       if not all(x):continue
       y=tuple(x[0]/a for a in x)
       if y not in ret:ret.add(y);yield y

def compressed(A,p,key):
   d=len(A[0]);R=Random(key);Mat=[[R.randrange(1,p) for n in range(d)] for s in range(8)]
   return [tuple(sum(x*y for x,y in zip(v,m))%p for m in Mat) for v in A]
def insert(B,w):
   Y=list(w)
   for i,x in B:
      if Y[i]:
         z=Y[i];Y=[(t-z*v)%P for t,v in zip(Y,x)]
   j=next((x for x,v in enumerate(Y) if v),None)
   if j is None:return B
   d=pow(Y[j],-1,P);return B+[(j,tuple(z*d%P for z in Y))]

def complete_circuit(c,C0,C1,s,L):
    B=[];D=[]
    for i in c:
       B=insert(B,C0[i]);D=insert(D,C1[i])
    if len(B)+len(D)>s+1:return
    if len(c)==s:L.add(tuple(sorted(c)));return
    closed=set(c);N=len(C0)
    def f(ids,l0,l1,p):
       if len(ids)==s:
          L.add(tuple(sorted(ids)));return
       for j in range(p,N):
         if j in closed:continue
         U=insert(l0,C0[j]); V=insert(l1,C1[j])
         if len(U)+len(V)<=s+1:f(ids+(j,),U,V,j+1)
    f(tuple(c),B,D,0)

def main():
  p=argparse.ArgumentParser()
  p.add_argument('input',type=Path);p.add_argument('circuits',type=Path);p.add_argument('out',type=Path)
  p.add_argument('--size',type=int,default=5);p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  start=time.monotonic();shape,T=data(a.input)
  rr=json.loads(a.circuits.read_bytes());assert 5<=a.size<=6
  R=[];found=[]
  for k in range(3):
     i,j=(k+1)%3,(k+2)%3
     B=[primitive(u[i])[0] for u in T];C=[primitive(u[j])[0] for u in T]
     Bm=compressed(B,P,1);Cm=compressed(C,P,3)
     L=set()
     for c in rr['results'][k]['circuits']:
       complete_circuit(c['ids'],Bm,Cm,a.size,L)
       assert time.monotonic()-start<a.seconds
     blocks=[];stats=Counter(candidate_completions=len(L))
     for u in sorted(L):
       E=[tuple(map(F,B[i0])) for i0 in u];H=[tuple(map(F,C[i0])) for i0 in u]
       rb=a.size-len(model(E));rc=a.size-len(model(H))
       if rb+rc>a.size+1:continue
       if rb==1 or rc==1:continue
       U=sat_coord([tensor(v,w) for v,w in zip(E,H)],a.size)
       if not any(val3(t)<0 for z in U for t in z):continue
       stats[f'saturated_supports_{rb}_{rc}']+=1
       if rb+rc<a.size+1:
         blocks.append(dict(ids=u,ranks=[rb,rc],tight=False,coordinate_generators=[[str(x) for x in w] for w in U]))
         continue
       X=tight(E,H)
       if not X or any(not any(w) for w in zip(*X)):
          stats['tight_no_full_support']+=1;continue
       out=[]
       for g in rational_points(X):
          z=rank1_point(E,H,g);assert z is not None
          b,c=z;vv=B0=primitive(b)[1]*primitive(c)[1]
          coeff=[x/vv for x in g]
          if min(map(val3,coeff))>=0:continue
          stats['detected_new_lattice_points']+=1
          out.append(dict(coefficients=list(map(str,coeff)),primitive_left=primitive(b)[0],primitive_right=primitive(c)[0]))
          if len(out)==32:break
       blocks.append(dict(ids=u,ranks=[rb,rc],tight=True,param_dimension=len(X),points=out,
              coordinate_generators=[[str(x) for x in w] for w in U]))
     print(k,stats,'blocks',len(blocks),flush=True)
     R.append(dict(mode=k,stats=stats,supports=blocks))
  s=dict(format=shape,rank=len(T),prime=P,max_support=a.size,results=R,
      scope='Completions of known primitive mod-3 circuits to the requested support. Exact Sylvester test after modular compression; tight case uses an exact reciprocal-coordinate linear system.')
  with a.out.open('x') as q:json.dump(s,q,indent=2);q.write('\n')
if __name__=='__main__':main()
