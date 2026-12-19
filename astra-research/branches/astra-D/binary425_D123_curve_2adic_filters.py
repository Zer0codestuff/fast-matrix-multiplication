"""2-integrality and gauge-invariant obstructions for exact rational rectangular families."""
from pathlib import Path
import collections,itertools,json,math,sys
from fractions import Fraction as Q
from flint import fmpq_poly,fmpq
D=(8,20,10);S=(0,8,28,38)
def lcm(U,V):
 R=U*V//U.gcd(V)
 return R/R[0]
def polynomial(v):
 return fmpq_poly([fmpq(str(x)) for x in v])
def val(x):
 x=Q(str(x))
 if not x:return 10**9
 return ((abs(x.numerator)&-abs(x.numerator)).bit_length()-1)-((x.denominator&-x.denominator).bit_length()-1)
def mm(X,Y):return [[sum(x*y for x,y in zip(row,col))for col in zip(*Y)]for row in X]
def rows(X,m,n):return [X[i*n:(i+1)*n]for i in range(m)]
def scalars(T):
    Z=[]
    for r in T:
        K=[]
        for a,b in zip(S,S[1:]):
            Y=r[a:b];d=fmpq_poly([1])
            for _,q in Y:d=lcm(d,q)
            K.append(([p*(d//q)for p,q in Y],d))
        Z.append(K)
    return Z
def trace_pair_obstructions(T):
 Z=scalars([T[r*38:(r+1)*38]for r in range(32)])
 X=[[mm(rows(Z[i][0][0],2,4),rows(Z[j][1][0],4,5)) for j in range(32)]for i in range(32)]
 C=[rows(x[2][0],5,2)for x in Z]
 def trace_idx(i,j,k):
    H=X[i][j];B=C[k]
    return sum(a*b for r,c in zip(H,zip(*B)) for a,b in zip(r,c))
 out=[];nonconstant=0
 for i,j in itertools.combinations(range(32),2):
    den=int(64)
    for k in (i,j):
     for t in range(3):den*=Z[k][t][1]
    for ax in range(3):
     a=[i]*3;b=[j]*3;a[ax],b[ax]=b[ax],a[ax]
     z=trace_idx(*a)*trace_idx(*b)
     if z.degree()!=den.degree()or (z and z!=den*(z[0]/den[0])):
      nonconstant+=1;continue
     value=z[0]/den[0]
     if val(value)<0:out.append({'slots':[i,j],'swapped_axis':ax,'constant':str(value),'trace_terms':[a,b]})
 return out,nonconstant
def run(path):
 T=json.loads(path.read_bytes())['curves'];out=[]
 for r in T:
    Y=[(polynomial(p),polynomial(q))for p,q in r['factors']]
    obs,nonc=trace_pair_obstructions(Y)
    z={'direction':r['direction'],'constant_negative_cycles':len(obs),'examples':obs[:4],'nonconstant_cycles':nonc}
    out.append(z);print(z,flush=True)
 Path(path.stem+'.two-adic.json').write_text(json.dumps({'curves':out},indent=2)+'\n')
if __name__=='__main__':run(Path(sys.argv[1]))
