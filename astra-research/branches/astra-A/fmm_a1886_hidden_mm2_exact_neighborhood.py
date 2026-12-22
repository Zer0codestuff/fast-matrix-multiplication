"""Bounded directed exact flip search from the three hidden-MM2 gauge families."""
from fmm_a1885_hidden_strassen_gauge_contact_portfolio import *
from fmm_a1371_realize_connected_contact_cascade import flip
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import sweep
from fmm_a1373_bridge_local_flip_beam import factor_key
import random,time

def diff(A,B):
 r=dict(A);m.add(r,B,-1);return r
def value(U,V,W):
 # U+t V = scale W; cheap rational elimination in the W pivot coordinate.
 j=next(iter(W));w=W[j];u=U.get(j,0);v=V.get(j,0)
 supp=set(U)|set(V)|set(W)
 pair=next(((V.get(i,0)*w-v*W.get(i,0),U.get(i,0)*w-u*W.get(i,0))for i in supp if V.get(i,0)*w-v*W.get(i,0)),None)
 if not pair:return None
 z=-Q(pair[1])/pair[0]
 if not z or z.denominator>12 or abs(z.numerator)>12:return None
 if not u+z*v:return None
 if any((U.get(i,0)+z*V.get(i,0))*w!=(u+z*v)*W.get(i,0)for i in supp):return None
 return z

def groupmap(T):
 D=co.defaultdict(list);K=[]
 for i,X in enumerate(T):
  L=[ray(U)for U in X];K.append(L)
  for h,k in enumerate(L):D[h,k].append(i)
 return D,K

def search(path,seconds=125):
 _,base0=read(path[0]['file']);Z0=tensor(base0);deadline=time.monotonic()+seconds
 seen=set();O=[];B=[];counter=co.Counter();rng=random.Random(1886);best=154
 for C in path:
  _,T=read(C['file'])
  A=set(range(143,154))
  for d,i,J in C['contacts']:A.update(J)
  B.append((0,T,A,[C['file']]))
 for lev in range(5):
  N=[]
  for s0,T,A,history in B:
   if time.monotonic()>deadline:break
   D,K=groupmap(T)
   todo=[(h,i,j)for (h,k),J in D.items()for i,j in it.combinations(J,2)if [i in A,j in A]!=[False,False]]
   rng.shuffle(todo);todo.sort(key=lambda v:-(v[1] in A and v[2] in A))
   for h,i,j in todo[:42]:
    if time.monotonic()>deadline:break
    P=[T[i],T[j]];X0,Y0=flip(*P,h,Q(0));X1,Y1=flip(*P,h,Q(1))
    R=co.Counter({Q(1):0,Q(-1):0})
    for f,g in zip((X0,Y0),(X1,Y1)):
     for d in range(3):
      if f[d]==g[d]:continue
      v0=diff(g[d],f[d])
      for (a0,W),G in D.items():
       if a0!=d or not set(G)-{i,j}:continue
       q=value(f[d],v0,dict(W))
       if q:R[q]+=1
    for z,hit in sorted(R.items(),key=lambda z:(-z[1],abs(z[0].numerator)+z[0].denominator))[:9]:
     counter['flips']+=1
     U,V=flip(*P,h,z)
     if not all(U) or not all(V):
      W=[U if s==i else V if s==j else X for s,X in enumerate(T)];W=[F for F in W if all(F)];changed=True
      crowd=set()
     else:
      W=list(T);W[i]=U;W[j]=V
      pairs=[(d,ray(F[d]))for F in (U,V)for d in range(3)]
      crowd=set(x for d,k in pairs for x in D.get((d,k),[])if x not in (i,j))
      changed=False
      for d,k in set(pairs):
       ix=[s for s in D.get((d,k),[])if s not in (i,j)]+[p for p in (i,j)if ray(W[p][d])==k]
       if len(ix)<2:continue
       if any(dependencies([W[s][q]for s in ix],m.P)[1]for q in range(3)if q!=d):changed=True;break
     AA=A|crowd|{i,j}
     score=len(AA)*2+hit+len(crowd)-2*int(z.denominator>1)
     if changed:
      counter['apparent_reductions']+=1
      WW=shorten(W);n=len(WW)
      if n<=best and n<154:
       assert tensor(WW)==Z0 and m.brent(WW)==36**3
       marker=(n,len(AA),factor_key(WW))
       if marker not in seen:
        seen.add(marker);best=min(best,n)
        name=f'FMM-A1886-hidden-mm2-neighborhood-lower{len(O)}-r{n}.json'
        m.dump_tape(name,WW,dict(history=history+[dict(h=h,i=i,j=j,t=str(z))],contacts=sorted(AA)))
        O.append(dict(witness=name,rank=n,coverage=len(AA)))
        print('exact new endpoint',O[-1],dict(counter),flush=True)
     # Additional shape prescreen of high-quality states by overall opposite bank.
     if len(W)==154 and not changed:
      sig=tuple(tuple(ray(f)for f in Y)for Y in W if Y is U or Y is V)
      code=(i,j,sig,len(A),history[0])
      if code not in seen:
       seen.add(code);N.append((score,W,AA,history+[dict(h=h,i=i,j=j,t=str(z))]))
     if best<=152:break
    if best<=152:break
  print('depth',lev,'frontier',len(N),'best',best,dict(counter),flush=True)
  if best<=152 or not N or time.monotonic()>deadline:break
  N.sort(key=lambda s:-s[0]);Q0=co.Counter();B=[]
  for item in N:
   key=item[3][0];Q0[key]+=1
   if Q0[key]<=3:B.append(item)
   if len(B)>=14:break
 return dict(checked=dict(counter),best=best,exact=O)

def main():
 P=json.load(open('FMM-A1885-hidden-strassen-gauge-contact-portfolio-result.json'));C=[T for Q0 in P for T in Q0['pilots'][:4]]
 R=search(C)
 with open('FMM-A1886-hidden-mm2-exact-neighborhood-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
