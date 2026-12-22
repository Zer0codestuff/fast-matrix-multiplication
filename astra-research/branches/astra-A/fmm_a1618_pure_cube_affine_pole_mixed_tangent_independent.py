"""Normal derivatives of leading balanced-product necessary tests at b=L."""
from pathlib import Path
from flint import fmpq_mat,fmpq,nmod_mat
import sympy as sp
import itertools as it,json,math,collections as co
from fmm_a1527_exact_completion_coordinates import exact
def main():
 H=exact();del H[(9,9,9)]
 records=json.loads(Path('FMM-A1578-pure-cube-pole-tangent-certificate-result.json').read_text())
 X=sp.symbols('p q r');R={}
 for d in records:
    h=d['h'];axes=[h,(h+1)%3,(h+2)%3]
    M=[fmpq_mat([[int(H.get(tuple((k,i,j)[axes.index(a)]for a in range(3)),0))for j in range(9)]for i in range(9)])for k in range(9)]
    def con(f):return sum((a*m for a,m in zip(f,M)),fmpq_mat(9,9))
    N=con(d['f']);G=N.inv();A,B,C=[con(d[k])*G for k in ('u','v','w')]
    C0=[A*B-B*A,B*C-C*B,C*A-A*C]
    def at(as0,z):
        W=sum((k*A for k,A in zip(z,as0)),fmpq_mat(9,9))
        return fmpq_mat([[W[i,j]for j in d['cols']]for i in d['rows']])
    Ls=[sp.Matrix([sp.Poly(s,*X).as_expr().coeff(k)for k in X])for s in d['factored']]
    items=list(it.combinations(range(8),2));cuts=[(0,*I)for I in it.combinations(range(1,8),3)]
    for rev in (0,1):
      target=axes[rev+1]
      def edit(z,sgn):
          E=fmpq_mat([[((int(j==8 and i==8)+sgn*int(i==z and j==8)) if rev==0 else (int(j==8 and i==8)+sgn*int(j==z and i==8)))for j in range(9)]for i in range(9)])*G
          return [fmpq_mat(9,9),B*E-E*B,E*A-A*E]
      edits=[[edit(z,sgn)for sgn in (1,-1)]for z in range(8)]
      Gs=[]
      for i,j in items:
          z=[fmpq(str(k))for k in Ls[i].cross(Ls[j])]
          assert any(z);U=at(C0,z)
          def value(E):
              V=at(E,z);return ((U+V).det()+(U-V).det())/2
          row=[(value(e[0])-value(e[1]))/2 for e in edits]
          den=math.lcm(*(int(z.denominator)for z in row))
          q1=sp.Poly(d['F1'],*X);value=q1.eval(dict(zip(X,[sp.Rational(str(a))for a in z])));row.append(fmpq(str(value)));den=math.lcm(*(int(z.denominator)for z in row))
          ln=[int(a*den)for a in row];cn=math.gcd(*ln)or 1
          Gs.append([x//cn for x in ln])
      cert=[]
      for I in cuts:
        B0=[g for (i,j),g in zip(items,Gs)if (i in I)!=(j in I)]
        r=fmpq_mat([a[:8]for a in B0]).rank()
        cert.append(dict(cut=list(I),rank=r,matrix=B0))
      print('held',h,'target',target,'hist',dict(co.Counter(t['rank']for t in cert)),flush=True)
      R.setdefault(target,[]).append(dict(held=h,partitions=cert))
 R2={}
 for target,S in R.items():
   pairs=[];P=1009;hist=co.Counter()
   for c,d in it.product(S[0]['partitions'],S[1]['partitions']):
      U=c['matrix']+d['matrix'];rank=nmod_mat([[x%P for x in row[:8]]for row in U],P).rank();aug=nmod_mat([[x%P for x in row]for row in U],P).rank()
      hist[rank,aug]+=1
      if rank==aug:pairs.append([c['cut'],d['cut'],rank])
   R2[target]=dict(combined_hist=[[list(k),v]for k,v in hist.items()],bad=pairs)
   print('target',target,R2[target]['combined_hist'],'bad',len(pairs),flush=True)
 with Path('FMM-A1618-pure-cube-affine-pole-mixed-tangent-independent-result.json').open('x')as file:json.dump(dict(tests=R,combined=R2),file,indent=2)
if __name__=='__main__':main()
