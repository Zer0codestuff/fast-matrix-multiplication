"""Singular-hyperplane column/row intersection and orthogonality certificate."""
from pathlib import Path
import itertools as it,json,random,collections as co
import sympy as sp
from flint import nmod_mpoly_ctx,nmod_mat
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1573_free_boundary_dyad_adjugate_pilot import piv
from fmm_a1631_double_L_full_wedge_balanced_bidegree import det
p=1009
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(6318409)
 C=nmod_mpoly_ctx.get(tuple('x'+str(i)for i in range(9)),p);X=C.gens()
 R=[]
 for J in json.loads(Path('FMM-A1628-double-L-exact-global-commutator-flag.json').read_text()):
  h=J['h'];a,b=(h+1)%3,(h+2)%3;n=8
  M=[nmod_mat([[int(H.get(tuple((k if r==h else i if r==a else j)for r in range(3)),0))%p for j in range(n)]for i in range(n)],p)for k in range(9)]
  def con(f):return sum((a*m for a,m in zip(f,M)),nmod_mat(n,n,p))
  N=con(J['f']);G=N.inv();z0=[m*G for m in M];hist=co.Counter();hit=None; bank=[]
  for tr in range(30):
   f=J['f'];u=J['u']if tr==0 else [rr.randint(-2,2)for _ in range(9)]
   A=con(u)*G
   z1=[A*m-m*A for m in z0]
   vs=[J['v']]+[[rr.randint(-2,2)for _ in range(9)]for _ in range(5)]
   for v in vs:
      K=sum((a*m for a,m in zip(v,z1)),nmod_mat(n,n,p))
      if K.rank()==6:break
   else:continue
   cs=piv(K);rs=piv(nmod_mat([[int(K[j,i])for j in range(n)]for i in cs],p));assert len(cs)==len(rs)==6
   def pri(W):return nmod_mat([[int(W[i,j])for j in cs]for i in rs],p)
   Z=[pri(W)for W in z1]
   q=det([[sum(int(m[i,j])*v0 for m,v0 in zip(Z,X))for j in range(6)]for i in range(6)],C)
   D=q.factor()[1]
   if len(D)!=6 or any(F.total_degree()!=1 or m!=1 for F,m in D):continue
   L=[];facts=[]
   for F,m in D:
      l=[int(F.to_dict().get(tuple(int(i==j)for j in range(9)),0))for i in range(9)];L.append(l)
      op=next(i for i,v0 in enumerate(l)if v0);vs0=[];polars=[[],[]]
      for _ in range(30):
         y=[rr.randrange(p) for _ in range(9)];y[op]=(y[op]-sum(a*b for a,b in zip(l,y))*pow(l[op],-1,p))%p
         if sum(sum(a*b for a,b in zip(l0,y))%p==0 for l0 in [[int(G0.to_dict().get(tuple(int(i==j)for j in range(9)),0))for i in range(9)]for G0,m in D])!=1:continue
         F0=sum((a*m for a,m in zip(y,Z)),nmod_mat(6,6,p))
         if F0.rank()!=5:continue
         for i,T in enumerate((F0.transpose(),F0)):
            W,k=T.nullspace();assert k==1
            polars[i].append([int(W[j,0])for j in range(6)])
         vs0.append(y)
         if len(vs0)>=12:break
      if not vs0:break
      facts.append(dict(form=l,samples=vs0,polars=polars))
   if len(facts)!=6:continue
   H0=pri(K).inv()
   out=[]
   for S in it.combinations(range(6),3):
      E,da=nmod_mat([v0 for j in S for v0 in facts[j]['polars'][0]],p).nullspace()
      F,db=nmod_mat([v0 for j in range(6)if j not in S for v0 in facts[j]['polars'][1]],p).nullspace()
      Ea=nmod_mat([[int(E[i,j])for j in range(da)]for i in range(6)],p)
      Fa=nmod_mat([[int(F[i,j])for i in range(6)]for j in range(db)],p)
      t=(Fa*H0*Ea).rank() if da and db else 0;state=(da,db,t)
      hist[state]+=1
      valid=da>=3 and db>=3 and da+db-t>=6
      pol=dict(U=list(S),candidate=state,survives=valid)
      if valid and da==db==3:
         E0,F0=Ea,Fa
         dims=[(nmod_mat([[int(E0[i,j])for j in range(3)]+[int(Q[i,j])for j in range(3)]for i in range(6)],p)).rank() for m in Z for Q in (m*H0*E0,)]
         dms=[nmod_mat(F0.tolist()+(F0*H0*m).tolist(),p).rank()for m in Z]
         pol.update(E=[[int(x)for x in r]for r in E0.tolist()],F=[[int(x)for x in r]for r in F0.tolist()],inv=all(d==3 for d in dims+dms),dims=dims,dms=dms)
      out.append(pol)
   cnt=sum(z['survives']and z.get('inv',True)for z in out)
   print(h,tr,'survives',cnt,'profiles',dict(co.Counter(tuple(z['candidate'])for z in out)),flush=True)
   cert=dict(h=h,f=f,u=u,v=v,rs=rs,cs=cs,factors=facts,partitions=out)
   bank.append(cert)
   if cnt==0:
      hit=cert
      break
   if len(bank)>=8:break
  # Common support charts fixed across candidates are needed for direct comparison.
  pass0=[]
  for D0 in bank:
     ps=[q for q in D0['partitions']if q['survives']and q.get('inv',True)]
     if any('E' not in q for q in ps):continue
     cc=tuple(D0['rs']),tuple(D0['cs'])
     if pass0 and cc!=(tuple(pass0[0][0]['rs']),tuple(pass0[0][0]['cs'])):continue
     pass0.append((D0,ps))
  def intersect_full(E,F):
     if len(E)!=6:
        return nmod_mat(E+F,p).rank()==6
     return nmod_mat([a+b for a,b in zip(E,F)],p).rank()==6
  pairs=[];bads=[]
  for k,l in it.combinations(range(len(pass0)),2):
     x,z=pass0[k][0]['u'],pass0[l][0]['u']
     A,B=[con(q)*G for q in (x,z)]
     if (A*B-B*A).rank()!=6:continue
     e,f=pass0[k][1],pass0[l][1]
     ok=[(i,j)for (i,P),(j,Q)in it.product(enumerate(e),enumerate(f))if intersect_full(P['E'],Q['E']) and intersect_full(P['F'],Q['F'])]
     pairs.append([k,l,ok])
  ed={(i,j):set(map(tuple,allowed))for i,j,allowed in pairs}
  for I in it.combinations(range(len(pass0)),3):
     E=list(it.combinations(I,2))
     if not all(q in ed for q in E):continue
     a,b,c=I
     cnt=sum((x,y)in ed[a,b] and (x,z)in ed[a,c] and(y,z)in ed[b,c] for x,y,z in it.product(*(range(len(pass0[i][1]))for i in I)))
     if not cnt:bads.append(I)
  print('joint',h,[(k,l,len(s))for k,l,s in pairs],'bad triples',bads,flush=True)
  R.append(dict(h=h,hist=[[k,z]for k,z in hist.items()],hit=hit,bank=bank,pairs=pairs,bad_triples=bads))
 with Path('FMM-A1633-double-L-coupled-saturated-transport.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
