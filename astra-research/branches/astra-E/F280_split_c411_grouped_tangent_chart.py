"""Preserve the 12 remaining exact A pairs at split t=1 and test the ten true transverse directions jointly."""
from collections import defaultdict,Counter
from itertools import product,permutations,combinations_with_replacement
from flint import fmpq,fmpq_poly,nmod_mat
from F279_split_c411_fixed_A_curves import prepare
from F193_nine_column_exact_tangent_lift import jac_columns
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv,cols0,rows0
from F253_pair_split_coordinate_pade import per_coordinate
from F175_r45_independent_receiver_atlas import p
from fractions import Fraction
from array import array
import json,time,sys,random

def setup(lift,prime,audit=False):
 J,q,T,D,F,S,src,res=prepare(lift,prime);assert not res
 A,B,C=D;n=len(T);off=B+C;dd=A+off;Sc=[];G=defaultdict(list)
 Q=[[R.entries()for R in U]for U in T]
 for i,(X,_,__)in enumerate(Q):
    s=next(w for w in X if w);Y=tuple(w/s for w in X);G[Y].append(i);Sc.append(s)
 groups=list(G.values());gn=len(groups);ig={i:g for g,L in enumerate(groups)for i in L};sz=A*gn;N=sz+n*off;base=[w for L in G for w in L]+[w for U in Q for R in U[1:]for w in R]
 def norm(U):
    V=[fmpq(0)]*N
    for g,L in enumerate(groups):
       i=L[0];X=[U.get(i*dd+j,0)/Sc[i]for j in range(A)];V[g*A:(g+1)*A]=X
       for i in L:
          Z=[U.get(i*dd+j,0)-Sc[i]*x for j,x in enumerate(X)]
          a=next(j for j,w in enumerate(Q[i][0])if w);s=Z[a]/Q[i][0][a]
          assert all(x==s*y for x,y in zip(Z,Q[i][0],strict=True))
          V[sz+i*off:sz+i*off+B]=[U.get(i*dd+A+j,0)+s*w for j,w in enumerate(Q[i][1])]
          V[sz+i*off+B:sz+(i+1)*off]=[U.get(i*dd+A+B+j,0)for j in range(C)]
    return V
 L0=[];O=[0,A,A+B]
 for j,d0 in enumerate(q):
    for u,v in product(range(d0),repeat=2):
       h0={}
       for h,W in enumerate(Q):
          k=(j-1)%3;q0=q[(j+1)%3]
          for a,x in enumerate(W[j]):
             if x and a//q0==v:h0[dd*h+O[j]+u*q0+a%q0]=x
          for a,x in enumerate(W[k]):
             if x and a%d0==u:h0[dd*h+O[k]+a//d0*d0+v]=-x
       L0.append(norm(h0))
 for h,W in enumerate(Q):
    for j in range(2):L0.append(norm({**{dd*h+O[j]+a:x for a,x in enumerate(W[j])if x},**{dd*h+O[2]+a:-x for a,x in enumerate(W[2])if x}}))
 for L in groups:
    for i,j in permutations(L,2):
       k=Sc[j]/Sc[i];L0.append(norm({**{i*dd+O[1]+a:k*w for a,w in enumerate(Q[j][1])if w},**{j*dd+O[2]+a:-w for a,w in enumerate(Q[i][2])if w}}))
 g0=len(L0);L0.extend([fmpq(0)]*sz+L for L in S)
 K=[norm({i:fmpq(w)for i,w in U})for U in J['tangent']];ix=sorted(range(len(K)),key=lambda i:(sum(bool(w)for w in K[i]),i));L0.extend(K[i]for i in ix);XX=len(L0)
 mod=lambda w:rational_mod(w,prime)
 M=nmod_mat(XX,N,[mod(w)for U in L0 for w in U],prime);R=pv(M.transpose());assert len(R)==244
 assert sum(i<g0 for i in R)==234 and sum(g0<=i<g0+len(S)for i in R)==6
 chosen=[i for i in R if i>=g0];names=[('fixed',src[i-g0])if i<g0+len(S)else ('moving',ix[i-g0-len(S)])for i in chosen]
 H=[L0[i]for i in chosen];print('tangent dimension',len(R),'gauge234, complement',names,'nonzero counts',[sum(bool(w)for w in U)for U in H],flush=True)
 V,JC0=jac_columns(q,T);JC=[]
 for g,L in enumerate(groups):
    for a in range(A):
       W=defaultdict(Fraction)
       for i in L:
          for k,v in JC0[i*dd+a]:W[k]+=Fraction(str(Sc[i]))*v
       JC.append([(k,v)for k,v in W.items()if v])
 JC.extend(JC0[i*dd+A+j]for i in range(n)for j in range(off));assert len(JC)==N
 if audit:
    C0=rows0(M,R,prime);co=pv(C0);X=cols0(C0,co,prime);v=int(X.det());assert v
    b=dict(rank=len(R),ambient_gauges=sum(i<g0 for i in R),directions=names,rows=R,columns=co,determinant=v)
    return J,q,T,D,groups,ig,Sc,base,H,names,V,JC,sz,b
 return J,q,T,D,groups,ig,Sc,base,H,names,V,JC,sz

def run(lift,prime,cap):
 tt=time.perf_counter();J,q,T,D,G,ig,Sc,base,H,names,V,JC,size=setup(lift,prime);A,B,C=D;n=len(T);off=B+C;N=len(JC)
 mod=lambda w:rational_mod(w,prime);JJ=[[(i,mod(w))for i,w in R if mod(w)]for R in JC]
 f=p/f'F280-split-grouped-rinv-{prime}.bin';fj=f.with_suffix('.json')
 if f.exists()and fj.exists():
    W=json.load(open(fj));u=W['cols'];r=W['rows'];AR=array('Q'if prime>2**32 else 'I')
    with f.open('rb') as h:AR.fromfile(h,len(u)**2)
    inv=nmod_mat(len(u),len(u),AR.tolist(),prime);del AR
 else:
    L=nmod_mat(V,N,prime)
    for j,R in enumerate(JJ):
       for i,w in R:L[i,j]=w
    u=pv(L);M=cols0(L,u,prime);r=pv(M.transpose());assert len(u)==len(r)==N-244
    inv=rows0(M,r,prime).inv();del L,M
    with f.open('wb')as h:
       for i in range(len(u)):array('Q'if prime>2**32 else 'I',[int(inv[i,j])for j in range(len(u))]).tofile(h)
    fj.write_text(json.dumps(dict(cols=u,rows=r,prime=prime,source=J['point']))+'\n')
 print('right inverse',len(u),time.perf_counter()-tt,flush=True)
 def mk(U):
    z=lambda u:[(i,x)for i,x in enumerate(u)if x]
    return [(z(U[ig[g]*A:(ig[g]+1)*A]),z(U[size+g*off:size+g*off+B]),z(U[size+g*off+B:size+(g+1)*off])) for g in range(n)]
 S0=[mod(w)for w in Sc];C1=[mod(w)for w in base]
 def project(W):
    a=inv*nmod_mat(len(r),1,[W.get(i,0)%prime for i in r],prime);R=[0]*N;Z=defaultdict(int,W)
    for i,h in enumerate(u):
       w=int(a[i,0]);R[h]=w
       if w:
          for k,v in JJ[h]:Z[k]-=w*v
    return R,not any(w%prime for w in Z.values())
 Q=[]
 M=[sum(X[i]*v for X,v in zip(H,[1]*10,strict=True))for i in range(N)]
 HG=[X for X in H];paths=[]
 for j in range(10):paths.append((names[j],HG[j]))
 paths.append(('all',M))
 for a in range(3):
    R=random.Random(280+a);t=[R.choice((-2,-1,1,2))for _ in range(10)]
    U=[sum(X[i]*c for X,c in zip(HG,t,strict=True))for i in range(N)]
    paths.append((t,U))
 for tag,U in paths:
    b=[mod(w)for w in U];Seq=[C1,b];F=[mk(C1),mk(b)];bad=None
    for k in range(2,cap+1):
       W=defaultdict(int)
       for i in range(k):
          for j in range(k-i+1):
             h=k-i-j
             if j>=k or h>=k:continue
             for g in range(n):
                for (a,x),(b,y),(c,z)in product(F[i][g][0],F[j][g][1],F[h][g][2]):W[(a*B+b)*C+c]-=S0[g]*x*y*z
       R,ok=project(W)
       if not ok:bad=k;break
       Seq.append(R);F.append(mk(R))
    rec=dict(axis=tag,formal_order=len(Seq)-1,first_failure=bad)
    if not bad:
       R,stats=per_coordinate(Seq,prime,12,12);rec['reconstruction']=stats
       if R:
         D0,Z=R;Ds=D0**3;W=defaultdict(fmpq_poly)
         for g,(X,Y,V0) in enumerate(mk(Z)):
            for (i,u0),(j,v0),(k,w) in product(X,Y,V0):W[(i*B+j)*C+k]+=Sc[g]*u0*v0*w
         rhs={((i*q[1]+j)*B+j*q[2]+k)*C+k*q[0]+i:Ds for i,j,k in product(*map(range,q))}
         rec['exact']={i:P for i,P in W.items()if P}==rhs
         if rec['exact']:
            assert U==[P[1]-D0[1]*P[0]for P in Z]
            rec.update(denominator=[str(w)for w in D0.coeffs()],numerators=[[[i,str(w)]for i,w in enumerate(V.coeffs())if w]for V in Z])
    Q.append(rec);print({a:b for a,b in rec.items()if a not in ['denominator','numerators']},time.perf_counter()-tt,flush=True)
    (p/f'F280-C411-SPLIT-GROUPED-EXACT-1426-{prime}.json').write_text(json.dumps(dict(source=J['point'],records=Q,directions=names,transverse=[[ (i,str(w))for i,w in enumerate(U)if w]for U in H],scope='Paire-preserving split-point grouped tangent, formal tests and exact rational curve lifts where verified. Not all curves imply a smooth ten-dimensional chart without joint identity.'),separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
