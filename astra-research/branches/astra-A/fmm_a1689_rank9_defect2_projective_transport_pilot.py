"""Defect two: force a shared relative GL2 gauge from both complement projections."""
from pathlib import Path
import itertools as it,json,random,collections as co
from flint import fmpq as Q,fmpq_mat as Mat,fmpq_mpoly_ctx
from fmm_a1631_double_L_full_wedge_balanced_bidegree import det
from fmm_a1684_finite_planes_order8_exact_transport import make,con,cut,cm
from fmm_a1682_rank9_exceptional_plane_saturated_recovery_pilot import eqsolve,fmt
from fmm_a1634_exact_double_L_two_pivot_transport import nu,ri
def stack(A,B):return Mat(A.tolist()+B.tolist())
def hstack(A,B):return Mat([a+b for a,b in zip(A.tolist(),B.tolist())])

def ex(A,b):
 M=Mat([list(a)+[b0]for a,b0 in zip(A,b)]);Q0,r=M.rref()
 if any(not any(row[:-1]) and row[-1] for row in Q0.tolist()):return None
 nx=len(A[0]);y=[Q(0)]*nx
 for row in Q0.tolist()[:r]:
    i=next(i for i,v in enumerate(row)if v)
    y[i]=row[-1]
 return y,nu(Mat(A))
def right(A):
 n=A.nrows();m=A.ncols();J=ri(A)
 W=cut(A,range(n),J).inv()
 return Mat([[W[J.index(i),j]if i in J else Q(0)for j in range(n)]for i in range(m)])
def recover(S,u,v,rr):
 n=S[0].nrows();A,B=[con(z,S,n)for z in (u,v)];K=cm(A,B);cs=ri(K)
 if len(cs)!=4:return None
 rs=ri(cut(K,range(n),cs).transpose())
 C=fmpq_mpoly_ctx.get(tuple('x'+str(i)for i in range(len(S))));XX=C.gens()
 def probe(A):
     D=[cm(A,M)for M in S];Uc=[cut(M,rs,cs)for M in D]
     V=[[sum(M[i,j]*x for M,x in zip(Uc,XX))for j in range(4)]for i in range(4)]
     ff=det(V,C).factor()[1]
     if not ff or any(t!=1 for a,t in ff):return None
     if any(a.total_degree()>2 for a,_ in ff):return None
     E=[];data=[];factors=[a for a,_ in ff];degrees=[int(a.total_degree())for a in factors]
     for j,P in enumerate(factors):
        V=[];W=[];samples=[];dim=len(S)
        if degrees[j]==1:
           l=[P.to_dict().get(tuple(int(i==j)for j in range(dim)),Q(0))for i in range(dim)]
           basis=nu(Mat([l]))
           def gen():
             cf=[rr.randint(-2,2)for _ in basis]
             return [sum(a*b for a,b in zip(cf,t))for t in zip(*basis)]
        else:
           g=[P.derivative(i)for i in range(dim)]
           H=Mat([[w.derivative(j)(*[Q(0)]*dim)for j in range(dim)]for w in g])
           if H.rank()<3:return None
           v0=None
           for nn in range(1,dim+1):
              J=list(it.combinations(range(dim),nn));rr.shuffle(J)
              for KK in J:
                 for es in it.product([-1,1],repeat=nn-1):
                    v=[Q(0)]*dim
                    for i,a in zip(KK,(1,*es)):v[i]=Q(a)
                    if P(*v):continue
                    grad=[w(*v)for w in g]
                    if any(grad):v0=v;break
                 if v0:break
              if v0:break
           if v0 is None:return None
           def gen():
              y=[Q(rr.randint(-2,2))for _ in range(dim)];a=P(*y);b=sum(x*y0 for x,y0 in zip(grad,y))
              return [a*v-b*y for v,y in zip(v0,y)]
        for _ in range(15):
           v=gen()
           assert not P(*v)
           if any(not p(*v)for i,p in enumerate(factors)if i!=j):continue
           Q0=con(v,Uc,4)
           if Q0.rank()!=3:continue
           V+=nu(Q0.transpose());W+=nu(Q0)
           samples.append(list(map(str,v)))
           if len(samples)==4:break
        if not V:return None
        E.append((V,W));data.append(dict(factor=str(P),samples=samples))
     out=[]
     for I in it.chain.from_iterable(it.combinations(range(len(factors)),k)for k in range(1,len(factors))):
        if sum(degrees[i]for i in I)!=2:continue
        a,b=nu(Mat([z for i in I for z in E[i][0]])),nu(Mat([z for i in range(len(factors))if i not in I for z in E[i][1]]))
        if len(a)==len(b)==2:out.append((Mat(a).transpose(),Mat(b),I))
     K0=cut(K,rs,cs);CL=cut(K,range(n),cs)*K0.inv();RL=K0.inv()*cut(K,rs,range(n))
     return [(CL*a,b*RL,I)for a,b,I in out],data
 U,V=probe(A),probe(B)
 if U is None or V is None:return ['slice factor or polars']
 stages=co.Counter()
 for (E0,F0,J0),(E1,F1,J1) in it.product(U[0],V[0]):
    R0=hstack(E0,E1)
    if R0.rank()!=4 or stack(F0,F1).rank()!=4:stages['not-complementary']+=1;continue
    ix=ri(R0.transpose());RR=cut(R0,ix,range(4)).inv()
    D=RR*cut(K,ix,range(n));V0=cut(D,[2,3],range(n));V1=-cut(D,[0,1],range(n))
    if E1*V0-E0*V1!=K:stages['sum']+=1;continue
    if stack(V0,F0).rank()!=2 or stack(V1,F1).rank()!=2:stages['wrong-duals']+=1;continue
    assert V0.rank()==V1.rank()==2
    P0=Mat(nu(R0.transpose()));Q0=Mat(nu(stack(V0,V1))).transpose()
    Tx,Ty=right(V0),right(V1)
    E0inv=right(E0.transpose()).transpose();E1inv=right(E1.transpose()).transpose()
    ls=[];rhs=[];bad=False
    for Z in S:
       A0,B0=cm(A,Z),cm(B,Z)
       a0=P0*A0*Tx; b0=P0*B0*Ty; a1=-E0inv*A0*Q0;b1=-E1inv*B0*Q0
       if a0*V0!=P0*A0 or b0*V1!=P0*B0 or -E0*a1!=A0*Q0 or -E1*b1!=B0*Q0:
          bad=True;break
       for i,j in it.product(range(a0.nrows()),range(2)):
          ls.append([a0[i,k]*int(s==j)for k,s in it.product(range(2),repeat=2)]);rhs.append(b0[i,j])
       for i,j in it.product(range(2),range(a1.ncols())):
          ls.append([int(k==i)*a1[l,j]for k,l in it.product(range(2),repeat=2)]);rhs.append(b1[i,j])
    if bad:stages['outside image']+=1;continue
    E=ex(ls,rhs)
    if E is None:stages['gauge inconsistent']+=1;continue
    sol,space=E
    def asmat(v):return Mat([v[:2],v[2:]])
    if space:
       C0=fmpq_mpoly_ctx.get(tuple('t'+str(i)for i in range(len(space))));X=C0.gens()
       W=[a+sum(b*x for b,x in zip(v0,X))for a,v0 in zip(sol,zip(*space))]
       if not W[0]*W[3]-W[1]*W[2]:
          stages['gauge singular']+=1;continue
       return ['P free',len(space)]
    P=asmat(sol)
    if not P.det():stages['gauge singular']+=1;continue
    U0=E0;U1=E1*P;V0=P.inv()*V0
    assert U1*V0-U0*V1==K
    f0=False;regs=[]
    for Z in S:
       rows=[];rhs=[]
       for K1,u0,v0 in ((cm(A,Z),U0,V0),(cm(B,Z),U1,V1)):
          for i,j in it.product(range(n),repeat=2):
             rows.append([Q(ii==i)*v0[l,j]for ii,l in it.product(range(n),range(2))]+
                         [-Q(jj==j)*u0[i,l]for l,jj in it.product(range(2),range(n))])
             rhs.append(K1[i,j])
       q=eqsolve(rows,rhs)
       if q is None:f0=True;break
       regs.append((Mat([q[2*i:2*i+2]for i in range(n)]),Mat([q[2*n:3*n],q[3*n:4*n]])))
    if f0:stages['all pair equation']+=1;continue
    if any(cm(A,B)!=U1*V0-U0*V1 for (A,(U0,V0)),(B,(U1,V1)) in it.combinations(zip(S,regs),2)):
       stages['other pair equation']+=1;continue
    return ['P recovered',piv if False else fmt(P)]
 return dict(u=u,v=v,rs=rs,cs=cs,certificates=[U[1],V[1]],counts=[len(U[0]),len(V[0])],stages=dict(stages))

def main():
 rr=random.Random(6311245)
 D=json.loads(Path('FMM-A1680-same-axis-rank9-exceptional-planes-pilot.json').read_text())
 O=[]
 for J in D:
   h=J['h']
   for k,D0 in enumerate(J['cases']):
     if D0['comm'] or D0['koszul']and D0['koszul']['rank']>9*D0['koszul']['atom']:continue
     if not all(q[0]=='chars'for q in D0['sources']):continue
     M,_=make(h,k);n=7
     hit=None
     states=co.Counter()
     for _ in range(35):
        f=[rr.randint(-2,2)for _ in range(6)];N=con(f,M,9);cs=ri(N)
        if len(cs)!=7:continue
        rs=ri(cut(N,range(9),cs).transpose())
        P0=Mat([[int(j==k)if j in rs else rr.randint(-3,3)for j in range(9)]for k in rs]);Q0=Mat([[int(j==k)if j in cs else rr.randint(-3,3)for k in cs]for j in range(9)])
        W=[P0*A*Q0 for A in M];G=con(f,W,n)
        if not G.det():continue
        S=[A*G.inv()for A in W]
        for j in range(15):
           u,v=[[rr.randint(-2,2)for _ in range(6)]for _ in range(2)]
           cert=recover(S,u,v,rr)
           if isinstance(cert,dict):
              hit=dict(f=f,P=fmt(P0),Q=fmt(Q0),**cert);break
           if isinstance(cert,list):states[cert[0]]+=1
        if hit:break
     print(h,k,D0['sources'],'certified fixed ref',hit and hit['stages'],'states',dict(states),flush=True)
     O.append(dict(h=h,k=k,sources=D0['sources'],hit=hit))
 with Path('FMM-A1685-rank9-defect2-relative-gauge-transport-projective-pilot.json').open('x')as file:json.dump(O,file)
if __name__=='__main__':main()
