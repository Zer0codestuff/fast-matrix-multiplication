"""Cross-core collinearity census on the physically exact 153 schemes."""
from pathlib import Path
import itertools as it,json,random,collections as co
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
P=1009
def fr(x):return x.numerator*pow(x.denominator,-1,P)%P
def modkey(z):
 v=next((x for x in z if x),0)
 if not v:return None
 w=pow(v,-1,P)
 return tuple((x*w)%P for x in z)
def modcoords(A,B,C):
 i=next((i for i in range(36)if A[i]),None);j=next((j for j in range(36)if (A[i]*B[j]-A[j]*B[i])%P),None)
 if j is None:return None
 d=(A[i]*B[j]-A[j]*B[i])%P;d=pow(d,-1,P)
 a=((C[i]*B[j]-C[j]*B[i])*d)%P;b=((A[i]*C[j]-A[j]*C[i])*d)%P
 if not a or not b:return None
 return (a,b) if all((a*x+b*y-z)%P==0 for x,y,z in zip(A,B,C)) else None
def main():
 paths=['FMM-A1457-full-r153-core-variant-0.json','FMM-A1538-inner-sequential-v2-2-r153.json','FMM-A1538-inner-sequential-v2-3-r153.json']
 R=[]
 for fn in paths:
    _,S=read(fn);assert len(S)==153
    X=[dict()for h in range(3)]
    for h in range(3):
      groups=co.defaultdict(list)
      for i,F in enumerate(S):groups[m.ray(F[h])].append(i)
      F=list(groups);Ty={k:set(int(i>=132)for i in groups[k])for k in F}
      V=[tuple(fr(dict(v).get(i,Q(0)))for i in range(36))for v in F]
      allcross=[];col=co.Counter();contacts=[]
      for k,v in enumerate(F):
        if Ty[v]=={0,1}:contacts.append(list(groups[v]))
      for i,j in it.combinations(range(len(F)),2):
        a,b=F[i],F[j]
        if Ty[a]|Ty[b]=={0}:continue
        for k,c in enumerate(F):
          if k in (i,j)or Ty[a]|Ty[b]|Ty[c]!={0,1}:continue
          if modcoords(V[i],V[j],V[k])is None:continue
          C=coordinate_target([dict(a),dict(b)],dict(c))
          if C is None or set(C)!={0,1}:continue
          x=[len(groups[v])for v in (a,b,c)]
          key=tuple(tuple(sorted(Ty[v]))for v in (a,b,c))
          col[str(key)]+=1
          allcross.append(dict(h=h,members=[groups[a],groups[b],groups[c]],coefs=[str(C[0]),str(C[1])],types=key))
      print(fn,h,'contacts',len(contacts),'collinear',len(allcross),dict(col),flush=True)
      X[h]=dict(h=h,contacts=contacts,triples=allcross)
    R.append(dict(file=fn,axes=X))
 with Path('FMM-A1622-full153-isolated-seed-bridge-frontier-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
