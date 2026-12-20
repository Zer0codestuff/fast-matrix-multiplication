"""Exact F2 compression of every small rank-63 c411 term packet via quotient dyad directions."""
from collections import Counter,defaultdict
from itertools import product,combinations,permutations
from math import comb
from fractions import Fraction
import json,time,sys,subprocess
from flint import nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv,cols0
from F294_c411_binary_chart_boundary_packet import bits,outer,basis,solve
from F175_r45_independent_receiver_atlas import p

def proj(D,x):
 y=0
 while x:
   k=x.bit_length()-1
   if k in D:x^=D[k][0]
   else:y^=1<<k;x^=1<<k
 return y
def as_tensor(L,D):
 a,b,c=D;w=0
 for x,y,z in L:w^=outer(x,outer(y,z,c),b*c)
 return w
def koszul(Y):
   ds=[max(k[i]for k in Y)+1 for i in range(3)];best=max(ds);info=[]
   for j in range(3):
      k,h=[i for i in range(3)if i!=j];d,b,c=[ds[u]for u in (j,k,h)]
      for a in range(1,d):
         dn=list(combinations(range(d),a));up=list(combinations(range(d),a+1));idx={e:i for i,e in enumerate(up)}
         Z=[0]*(len(dn)*b)
         for z in Y:
             x=z[j]
             for m,L in enumerate(dn):
                 if x in L:continue
                 u=idx[tuple(sorted((*L,x)))];i=u*c+z[h];q=m*b+z[k];Z[q]^=1<<i
         r=len(basis(Z));n=comb(d-1,a);hi=(r+n-1)//n;best=max(best,hi)
         info.append([j,a,r,n])
   return best,info
def primitive_reduce(y,dim,k):
 a,b,c=dim;n=0;target=y
 for i in range(a):
    s=(y>>(i*b*c))&((1<<(b*c))-1)
    n+=bool(s)
 G=[(y>>(i*b*c))&((1<<(b*c))-1)for i in range(a)];D=basis(G);rk=len(D);h=k-1-rk
 if h<0:return None,True,dict(rk=rk)
 if h>2:return None,False,dict(rk=rk,quotient=h)
 cat=defaultdict(list)
 for r,s in product(range(1,1<<b),range(1,1<<c)):
    x=outer(r,s,c);z=proj(D,x);cat[z].append((x,r,s))
 m0=cat[0]
 B={k:basis([x for x,t,u in A])for k,A in cat.items()}
 zz=[(),*((i,)for i in B if i)] if h>=1 else [()]
 if h>=2:zz.extend((i,j,i^j)for i,j in combinations([a for a in B if a],2)if i^j not in B or j<i^j)
 best=None
 for X in zz:
    V=m0+[e for i in X for e in cat.get(i,())]
    B0=basis([x for x,r,s in V]);F=[solve(B0,x)for x in G]
    if any(x is None for x in F):continue
    M=[]
    for i,(x,r,s)in enumerate(V):
       v=sum(1<<j for j,w in enumerate(F)if (w>>i)&1)
       if v:M.append((v,r,s))
    assert len(M)<=k-1 and as_tensor(M,dim)==target
    best=M;break
 return best,True,dict(rk=rk,quotient=h,classes=len(B),competitors=len(zz))
def run(k,f,cap):
 tt=time.perf_counter();q,T=get(f);A,B,C=[q[j]*q[(j+1)%3]for j in range(3)];n=len(T);D=[A,B,C];assert n==63
 assert all(Fraction(str(w)).denominator%2 for U in T for V in U for w in V)
 Z=list(zip(*T,strict=True));A0=[[rational_mod(w,2)for X in U for w in X]for U in Z]
 txt=f'{k} {n} {A} {B} {C}\n'+'\n'.join(' '.join(map(str,U))for U in A0)+'\n'
 C0=json.loads(subprocess.check_output([p/'F296_binary_simultaneous_packet_defects.run'],input=txt,text=True))
 print('exact factor circuits candidate subsets',f,k,C0['all_defective'],C0['counts'],time.perf_counter()-tt,flush=True)
 stats=Counter();unclosed=[];witnesses=[]
 S0=[tuple(sum(rational_mod(w,2)<<i for i,w in enumerate(U))for U in R)for R in T]
 goal=0
 for i,j,z in product(*map(range,q)):goal^=1<<(((i*q[1]+j)*B+j*q[2]+z)*C+z*q[0]+i)
 assert as_tensor(S0,D)==goal
 for s,S in enumerate(C0['simultaneous_defects']):
    if cap and s>=cap:break
    Mat=[nmod_mat(D[j],len(S),[rational_mod(Z[j][i][k],2)for k in range(D[j])for i in S],2)for j in range(3)]
    ip=[pv(Y.transpose())for Y in Mat];r=list(map(len,ip));stats['exact factor rank '+str(r)]+=1
    V=[[X for X in cols0(Mat[j].transpose(),ip[j],2).tolist()]for j in range(3)]
    V=[list(map(lambda x:sum(int(w)<<i for i,w in enumerate(x)),X))for X in V]
    P=list(zip(*V,strict=True));tensor=as_tensor(P,r)
    Y=[(u//(r[1]*r[2]),u//r[2]%r[1],u%r[2])for u in bits(tensor)]
    rr,C1=koszul(Y)
    if rr>=k:stats['Koszul closes']+=1;continue
    done=False
    for i in sorted(range(3),key=lambda j:-r[j]):
       perm=[i]+[j for j in range(3)if j!=i];d0=[r[j]for j in perm];p0=[tuple(R[j]for j in perm)for R in P];y=as_tensor(p0,d0)
       M,ok,L=primitive_reduce(y,d0,k)
       if M is None and ok:
          done=True;stats['dyad quotient closes']+=1;break
       if M is None:continue
       lifts=[]
       for j in range(3):
          c=pv(Mat[j]);X=cols0(Mat[j],c,2);Y0=cols0(X.transpose(),ip[j],2).transpose();assert len(c)==len(ip[j]);L=X*Y0.inv();expect=cols0(Mat[j].transpose(),ip[j],2).transpose();assert L*expect==Mat[j]
          lifts.append([sum(int(L[i,j0])<<i for i in range(D[j]))for j0 in range(r[j])])
       I=tuple(perm.index(j)for j in range(3));N=[]
       for R in M:
          z=[]
          for j,h in enumerate(I):
             x=0
             for a in bits(R[h]):x^=lifts[j][a]
             z.append(x)
          N.append(tuple(z))
       U=[W for j,W in enumerate(S0)if j not in S]+N
       assert as_tensor(U,D)==goal
       fn=p/f'F296-3x3x9-m{len(U)}-F2-EXACT-PACKET.json'
       rec=dict(slot_ids=S,shape=q,field='F2',source=f,local_primitive_type=d0,terms=[[list(bits(x))for x in R]for R in U],exact_coefficients=6561)
       fn.write_text(json.dumps(rec,indent=2)+'\n');witnesses.append(fn.name);print('FOUND',fn.name,S,time.perf_counter()-tt,flush=True)
       done=True;break
    if not done:unclosed.append(dict(slots=S,ranks=r,rank_lower=rr,flattenings=C1))
    if witnesses:break
 out=dict(source=f,terms=k,initial_subsets=comb(n,k),eligible=C0['all_defective'],stats=stats,unclosed=unclosed,witnesses=witnesses,seconds=time.perf_counter()-tt,
    scope='Binary field only. If all k-subsets checked, exact packet lower via either factor rank, Koszul, or complete quotient span with quotient dimension at most2. Not a global rank lower or lift.')
 (p/f'F296-C411-F2-EXACT-ALL-{k}-PACKETS.json').write_text(json.dumps(out,indent=2)+'\n')
 print({a:b if a!='unclosed'else len(b)for a,b in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]))
