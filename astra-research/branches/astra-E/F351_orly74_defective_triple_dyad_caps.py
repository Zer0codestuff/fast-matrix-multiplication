"""Nested exact small pencil tests inside defective triple caps of the Orly74 dyad span."""
from collections import Counter
from itertools import product
from flint import fmpq,fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F299_stock_268_oblique_crop_completion import canonical
from F175_r45_independent_receiver_atlas import p
import json,time,sys

def vstack(A,B):return fmpq_mat(A.tolist()+B.tolist())
def hstack(A,B):return fmpq_mat([a+b for a,b in zip(A.tolist(),B.tolist(),strict=True)])
def pencil(A,B):
   # (B-t A)x = 0. First quotient the common fixed kernel; every remaining
   # rank drop below generic rank is a root of a single exact minor.
   J=ys(vstack(A,B));a=cols(A,J);b=cols(B,J);n=len(J);best=None
   if not n:return [],False,0
   for t in (1,-1,2,-2,*range(3,n+2)):
      M=b-t*a;R=ys(M)
      if best is None or len(R)>len(best[1]):best=(t,R,ys(cols(M,R).transpose()))
      if len(R)==n:break
   t,R,I=best;M=rows(cols(b-t*a,R),I);V=M.inv()*rows(cols(a,R),I)
   roots={t+1/s for s,e in V.charpoly().roots()if s}
   if len(R)<n:roots.update(map(fmpq,[-2,-1,1,2,3]))
   return sorted(x for x in roots if x),len(R)<n,n-len(R)

def run(fn,fixed,limit):
   tt=time.perf_counter();q,T=get(fn);r=len(T);a0,b0=[i for i in range(3)if i!=fixed];A,B,C=[[U[j]for U in T]for j in (a0,b0,fixed)];a,b,c=[len(U[0])for U in (A,B,C)]
   O=fmpq_mat([[A[g][i]*C[g][j]for g in range(r)]for i,j in product(range(a),range(c))]);B0=fmpq_mat(B);I=ys(O.transpose());OI=rows(O,I).inv()
   J=sorted(set(range(a*c))-set(I));N=rows(O,J)
   P=[]
   for V in C:
      U=fmpq_mat(a*c,a)
      for i,j in product(range(a),range(c)):U[i*c+j,i]=V[j]
      g=OI*rows(U,I);P.append((rows(U,J)-N*g,g))
   defects=json.loads((p/f'F349-ORLY74-DYAD-SPAN-CAP-3-RAYS-LEG{fixed}.json').read_text())['records']
   hist=Counter();new={};loops=0;known={(canonical(U)[0],canonical(V)[0])for U,V in zip(A,C,strict=True)}
   for S,k in defects[:limit or len(defects)]:
      if k<0:continue
      E=hstack(hstack(P[S[0]][0],P[S[1]][0]),P[S[2]][0])
      L=null(E);h=L.ncols();hist['caps visited']+=1
      if h==3:continue
      U,V,W=[rows(L,range(j*a,(j+1)*a))for j in range(3)]
      Z,singular,n0=pencil(U,V);hist[f'generic outer deficit {n0}']+=1
      if not Z:continue
      for t in Z:
         D=null(V-t*U);Q=U*D;P0=W*D
         if not any(Q.entries()):continue
         L1,sing1,n1=pencil(Q,P0);hist[f'generic inner deficit {n1}']+=1
         for z in L1:
            Q0=null(P0-z*Q);A0=Q*Q0
            c0=canonical([x+t*y+z*w for x,y,w in zip(*[C[j]for j in S],strict=True)])[0]
            for U0 in A0.transpose().tolist():
               if not any(U0):continue
               a1=canonical(U0)[0];key=a1,c0
               if key in known or key in new:continue
               new[key]=dict(cap=S,t=str(t),z=str(z),A=list(map(str,a1)),C=list(map(str,c0)),outer_deficit=n0,inner_deficit=n1)
               print('new exact ray',new[key],time.perf_counter()-tt,flush=True)
      loops+=1
      if loops%500==0:print('nested runs',loops,'stats',hist,'new',len(new),time.perf_counter()-tt,flush=True)
   out=dict(stock=fn,fixed=fixed,limit=limit,rank_one_rays=list(new.values()),counts=hist,seconds=time.perf_counter()-tt,
    scope='C triples demonstrably independent modulo good prime. Every genuinely isolated rational nested parameter is bounded by an exact selected minor when generic rank reaches the quotient size. Continuous deficient blocks receive finite rational sampling. No all-factor-space assertion.')
   (p/f'F351-ORLY74-DEFECTIVE-TRIPLE-DYAD-CAPS-LEG{fixed}-limit{limit}.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print({k:v if k!='rank_one_rays'else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
