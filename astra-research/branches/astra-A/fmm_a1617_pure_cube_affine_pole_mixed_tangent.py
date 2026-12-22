"""Full first-order balanced-product ideal, including coincident cross-line intersections."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from flint import nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
P=1009
pts=[(i,j,1)for i in range(9)for j in range(9-i)]
qmons=[(i,j,4-i-j)for i in range(5)for j in range(5-i)]
def mod(x):
 a,b=sp.fraction(x)
 return int(a)*pow(int(b),-1,P)%P
def main():
 H=exact();del H[(9,9,9)]
 records=json.loads(Path('FMM-A1578-pure-cube-pole-tangent-certificate-result.json').read_text())
 X=sp.symbols('p q r');R={}
 for d in records:
    h=d['h'];axes=[h,(h+1)%3,(h+2)%3]
    M=[nmod_mat([[int(H.get(tuple((k,i,j)[axes.index(a)]for a in range(3)),0))%P for j in range(9)]for i in range(9)],P)for k in range(9)]
    def con(f):return sum(((a%P)*m for a,m in zip(f,M)),nmod_mat(9,9,P))
    G=con(d['f']).inv();A,B,C=[con(d[k])*G for k in ('u','v','w')]
    C0=[A*B-B*A,B*C-C*B,C*A-A*C]
    def at(as0,z):
        W=sum((k*A for k,A in zip(z,as0)),nmod_mat(9,9,P))
        return nmod_mat([[int(W[i,j])for j in d['cols']]for i in d['rows']],P)
    Ls=[sp.Poly(s,*X)for s in d['factored']]
    vals=[[mod(L.eval(dict(zip(X,z))))for L in Ls]for z in pts]
    cuts=[(0,*I)for I in it.combinations(range(1,8),3)]
    def prod(xs):
        a=1
        for x in xs:a=(a*x)%P
        return a
    for rev in (0,1):
      target=axes[rev+1]
      def edit(z,sgn):
          E=nmod_mat([[((int(j==8 and i==8)+sgn*int(i==z and j==8)) if rev==0 else (int(j==8 and i==8)+sgn*int(j==z and i==8)))%P for j in range(9)]for i in range(9)],P)*G
          return [nmod_mat(9,9,P),B*E-E*B,E*A-A*E]
      edits=[[edit(z,sgn)for sgn in (1,-1)]for z in range(8)]
      Gs=[]
      for z in pts:
          U=at(C0,z)
          def value(E):
              V=at(E,z);return ((U+V).det()+(U-V).det())/2
          Gs.append([int((value(e[0])-value(e[1]))/2) for e in edits])
      G1=sp.Poly(d['F1'],*X);Gs=[row+[mod(G1.eval(dict(zip(X,z))))]for row,z in zip(Gs,pts)]
      W=nmod_mat(Gs,P)
      cert=[]
      for I in cuts:
        B0=[]
        O=[i for i in range(8)if i not in I]
        for z,r in zip(pts,vals):
            a=prod(r[i]for i in I);b=prod(r[i]for i in O)
            m=[prod(pow(k,t,P)for k,t in zip(z,idx))for idx in qmons]
            B0.append([a*x%P for x in m]+[b*x%P for x in m])
        K,n=nmod_mat(B0,P).transpose().nullspace();assert n==16
        Y=nmod_mat([[int(K[j,i])for j in range(45)]for i in range(n)],P)*W
        cert.append(dict(cut=list(I),rank=nmod_mat([[int(z)for z in row[:8]]for row in Y.tolist()],P).rank(),matrix=[[int(z)for z in row]for row in Y.tolist()]))
      print('held',h,'target',target,'hist',dict(co.Counter(t['rank']for t in cert)),flush=True)
      R.setdefault(target,[]).append(dict(held=h,partitions=cert))
 R2={}
 for target,S in R.items():
   pairs=[];hist=co.Counter()
   for c,d in it.product(S[0]['partitions'],S[1]['partitions']):
      U=c['matrix']+d['matrix'];rank=nmod_mat([r[:8]for r in U],P).rank();aug=nmod_mat(U,P).rank()
      hist[rank,aug]+=1
      if rank==aug:pairs.append([c['cut'],d['cut'],rank])
   R2[target]=dict(combined_hist=[[list(k),v]for k,v in hist.items()],bad=pairs)
   print('target',target,R2[target]['combined_hist'],'bad',len(pairs),flush=True)
 with Path('FMM-A1617-pure-cube-affine-pole-mixed-tangent-result.json').open('x')as file:json.dump(dict(tests=R,combined=R2),file,indent=2)
if __name__=='__main__':main()
