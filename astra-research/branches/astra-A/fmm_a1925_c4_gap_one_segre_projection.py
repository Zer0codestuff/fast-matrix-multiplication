"""Exact center-disjoint certificate for the generic C4/B5 graph."""
from fmm_a1922_full_a4_b5_c4_koszul_pilot import *
def pencil(base,keep,t):
 A=[(base[j]+t[j-2,0]*keep[0]+t[j-2,1]*keep[1])[2:,:]for j in [2,3]]
 x,y=sp.symbols('x y')
 M=x*A[0]+y*A[1]
 J=[sp.factor(M[:,j].det())for j in it.combinations(range(4),3)]
 return A,J
def main():
 R=[]
 for k in range(3):
  for h in range(2):
   base,keep=newFam(k,h)
   a,b,c,d=sp.symbols('a b c d')
   A,J=pencil(base,keep,sp.Matrix([[a,b],[c,d]]))
   x,y=sp.symbols('x y')
   assert all(sp.Poly(z,x,y).total_degree()==3 for z in J if z)
   # Explicit specialization with no common projective root proves a nonempty open chart.
   ok=None
   for seed in range(1,60):
    r=random.Random(968400+seed)
    t={a:r.randint(-3,3),b:r.randint(-3,3),c:r.randint(-3,3),d:r.randint(-3,3)}
    J0=[z.subs(t)for z in J]
    X=[z.subs(y,1)for z in J0]
    G=sp.gcd_list(X)
    if G not in [1,-1] and x in G.free_symbols:continue
    if not any(z.subs({x:1,y:0})for z in J0):continue
    ok=dict(t={str(k):v for k,v in t.items()},binary_minors=list(map(str,J0)),affine_gcd=str(G));break
   R.append(dict(core=k,sector=h,formula=list(map(str,J)),open_witness=ok))
   print(k,h,'symbolic',J,'open witness',ok,flush=True)
 with open('FMM-A1925-c4-gap-one-segre-projection-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
