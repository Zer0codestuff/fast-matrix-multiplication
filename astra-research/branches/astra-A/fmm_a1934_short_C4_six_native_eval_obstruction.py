"""All six 8×5×4 shortened cores forbid C≤3 for a size-six packet."""
from fmm_a1933_short_bline_and_full_native_replay import *
def main():
 S,*_=frame();R=[]
 for J,t,k,g,w,K,W,d in targets():
  if J[0]<100 or tuple(sorted(d))!=(4,5,8):continue
  old=[len(span(S[i][h]for i in g))for h in range(3)];F=make(S,g,w,t['c']);A=[old.index(k)for k in (8,6,4)]
  L=prep(F,A);i=next(i for i,(V,N,X,Y) in enumerate(L)if V[0].rows==2)
  soft=L[i][0];stiff,native,*_=L[1-i]
  n=[p*native[0]+q*native[1]for p,q in [(1,0),(0,1),(1,1),(1,-1)]if(p*native[0]+q*native[1]).rank()==1]
  assert len(n)==2 and sp.Matrix.hstack(*n).rank()==2
  N=[next(X[k,:]for k in range(X.rows)if any(X[k,:]))for X in n]
  assert sp.Matrix.vstack(*stiff).rank()==4
  y=sp.Symbol('n');
  Z=[]
  for h in range(4):
   x=sp.symbols('p:3');a=iter(x);q=sp.Matrix([sp.Integer(1)if j==h else next(a)for j in range(4)])
   S0=sp.Matrix.hstack(*[Q*q for Q in stiff]);S1=sp.Matrix.hstack(*[Q*q for Q in soft])
   b=[(v*q)[0]for v in N]
   for choice in [(0,),(1,),(0,1)]:
    z=sp.prod([b[j]for j in choice])
    E=[b[j]for j in range(2)if j not in choice]
    p=len(choice)+1
    E += [S0.extract(I,K).det()for I,K in it.product(it.combinations(range(3),p),it.combinations(range(4),p))]
    if len(choice)==2:
     E += [S1[:,I].det()for I in it.combinations(range(4),2)]
    G=sp.groebner(E+[y*z-1],y,*x)
    assert list(G)==[1],(J,h,choice,G)
    Z.append(dict(chart=h,active_stiff_natives=list(choice),ideal=['1']))
  R.append(dict(target=J,short_host=k,certificates=Z))
  print(J,len(Z),'exact empty charts',flush=True)
 with open('FMM-A1934-short-C4-six-native-eval-obstruction-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
