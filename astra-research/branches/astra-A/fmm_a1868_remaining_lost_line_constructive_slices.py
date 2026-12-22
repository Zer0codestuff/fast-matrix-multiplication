"""Look for exact shortcut in one-line quotient, and recover witness or note upper."""
from fmm_a1857_lost_ray_quotient_saturation import *
from fmm_a1823_affine_near_block_koszul_robustness import rr
from fmm_a1240_pole_packet_ranks import marginal_pivots

def short(K):
 d=[len(span(F[h]for F in K))for h in range(3)]
 Y=tensor(K);R=[]
 for h in range(3):
  a,b=((h+1)%3,(h+2)%3)
  V=[sp.Matrix(d[a],d[b],lambda i,j:sp.Rational(Y.get(tuple([k,i,j][(q-h)%3]for q in range(3)),0)))for k in range(d[h])]
  B=[]
  for u in it.product(range(-2,3),repeat=d[h]):
   if next((z for z in u if z),0) not in (1,2):continue
   T=sum((z*F for z,F in zip(u,V)),sp.zeros(d[a],d[b]))
   if not any(T):continue
   i,j=next((x,y)for x in range(T.rows)for y in range(T.cols)if T[x,y])
   if T[:,j]*T[i,:]!=T*T[i,j]:continue
   if residue({i:z for i,z in enumerate(u)if z},pivots({i:z for i,z in enumerate(v)if z}for v in B)):B.append(u)
   if len(B)==d[h]:
    E=sp.Matrix(B);N=E.inv()
    F=[]
    for j,u0 in enumerate(B):
     M=sum((z*V0 for z,V0 in zip(u0,V)),sp.zeros(d[a],d[b]))
     i,l=next((x,y)for x in range(M.rows)for y in range(M.cols)if M[x,y])
     W=[None]*3
     W[h]={i:Q(str(v))for i,v in enumerate(N[:,j])if v}
     W[a]={i:Q(str(v))for i,v in enumerate(M[:,l])if v}
     pivot=M[i,l]
     W[b]={i:Q(str(v/pivot))for i,v in enumerate(M[i,:])if v}
     F.append(W)
    assert tensor(F)==Y
    R.append((h,F,B))
    break
 return min(R,key=lambda v:len(v[1])) if R else (None,K,None)
def main():
 S,I,_,_=frame();R=[]
 for J,t,k,g,w,K,W,d in targets():
  if J[0]<100:continue
  cut=t['c'];base=pivots([w]);F=[[residue(x,base)if j==cut else x for j,x in enumerate(S[i])]for i in g]
  R0=[]
  for G in (F[:5],F[5:]):
   G=[F0 for F0 in G if all(F0)];B=[span(F0[h]for F0 in G)for h in range(3)]
   X=[[coordinate_target(B[h],F0[h])for h in range(3)]for F0 in G]
   h,Y,C=short(X)
   YY=[]
   for Y0 in Y:
    Y1=[]
    for j,U in enumerate(Y0):
     z={}
     for i,v in U.items():m.add(z,B[j][i],v)
     Y1.append(z)
    YY.append(Y1)
   assert tensor(G)==tensor(YY)
   R0.append((len(G),[len(V)for V in B],h,len(Y),C,YY))
  U=sum(x[3]for x in R0)
  print(J,'cut',cut,'whole dim',d,'sectors',[(x[1],x[3])for x in R0],'upper',U,flush=True)
  R.append(dict(E=J,cut=cut,d=d,old_block=k,upper=U,terms=[[[[i,str(q)]for i,q in F.items()]for F in T]for x in R0 for T in x[5]],sectors=[dict(d=x[1],chosen=x[2],upper=x[3],rows=x[4])for x in R0]))
 with open('FMM-A1868-remaining-lost-line-constructive-slices-result.json','x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
