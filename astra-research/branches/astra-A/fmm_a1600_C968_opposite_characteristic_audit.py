"""Audit index shifts and opposite repeat equations in coefficient characteristic q."""
import itertools as it,json,math
from pathlib import Path
import sympy as sp
from flint import nmod_mat
def main():
 R=[]
 for q in list(sp.primerange(3,110)):
    I=set(range(2,q));Pairs=sorted({tuple(sorted((i,(-i)%q)))for i in I if (-i)%q in I})
    checked=0;exception=[];H=0
    for A,B in Pairs:
      i,j=(A,B)if A%2==0 else (B,A)
      assert i+j==q and i%2==0 and j%2==1 and math.gcd(i,j)==1
      d=pow(i,-1,q)
      def rr(t,y):return pow(y%q,t,q)
      # Unknowns X_0...X_{q-1}, C0, C1 with Y=X+C0.
      D=[]
      for y in range(q):
          k=(y+2*d)%q
          z=[0]*(q+2);z[y]+=rr(i,y);z[k]-=rr(j,k);z[q]-=rr(j,k);z[q+1]-=1
          D.append(z)
          k=(y+2)%q
          f=rr(i,y)-rr(i,y+2);g=rr(i,y)-rr(i,y-2)
          z=[0]*(q+2);z[k]+=f;z[y]+=g;z[q]+=g;D.append(z)
          f=rr(j,y)-rr(j,y+2);g=rr(j,y)-rr(j,y-2)
          z=[0]*(q+2);z[k]+=f;z[y]+=g;z[q]+=f;D.append(z)
      nb=q+2-nmod_mat([[x%q for x in z]for z in D],q).rank()
      H+=nb;checked+=1
      if pow(2,i,q)!=1:assert nb==0
      else:assert nb<=4;exception.append([i,nb])
    ord0=int(sp.n_order(2,q));period=math.lcm(2,ord0)
    assert (q<=5 and not exception)or(period>=6)
    assert len(exception)==(q-3)//period
    assert 4*len(exception)<=q-1 and H<=q-1
    R.append(dict(q=q,opposite_pairs=checked,exception=exception,period=period,upper_via_bound=4*len(exception),kernel_of_opposite_equations=H))
 print('prime controls',len(R),'pairs',sum(d['opposite_pairs']for d in R),'exceptional cases',sum(len(d['exception'])for d in R),'remaining ledger dimensions',sum(d['kernel_of_opposite_equations']for d in R))
 with Path('FMM-A1600-C968-opposite-characteristic-audit-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
