"""Optimize the boundary/lower allocation, keeping shared incidence explicit."""
from pathlib import Path
from itertools import product
import sys,json,time,hashlib
from sympy import eye,Matrix,Rational
from E35_even_gauge_control_materialize import basis,transfer
from E35_three_defect_triple_star_masks import archival
from materialize_even_LITA_star_masks import chart as existing_chart
from scout_even_LITA_shared_star_outer import rank_even,rebate

def candidates(d,k,w):
 if w<d:
    r,k=rebate(d,k,w);return [(r,k,'narrow',0,0)]
 k=min(k,d)
 if w==2*d:
    r,k=rebate(d,k,w);return [(r,k,'full',0,0)]
 S=set(range(1,1+k))if k<d else set(range(d));C=[]
 for b in range(3):
    q=w-(d-1)-b
    if not 0<=q<=d:continue
    m=min(k,q)if k>=3 else max(0,k+q-d);v=k*(w+d-1)+(k-2)*m-int(k==d)+(d if k==d else int(k==d-1));
    # With all lower directions and all row stars, the old pi(0,1)
    # suppresses one further cross-ordinary slot.
    v-=int(q==d and k==d)
    C.append((v,k,'zero-sum'if not b else 'full-pair',b,q))
 return sorted(C,reverse=True)

def geometry(d,k,w,info):
 n=2*d;I=eye(n);d0=0
 if info[2]in ('narrow','full'):return existing_chart(d,k,w)[:2]
 v,k,u,b,q=info;S=list(range(1,1+k))if k<d else list(range(d));R=[(I[:,h]+I[:,h+d]).T for h in S];mu=sum((I[:,j]-I[:,d+j]for j in range(d)),Matrix.zeros(n,1))*Rational(1,2*(d-2));C=[(I[:,j]-I[:,d0]).T for j in range(1,d)];
 if b==1:C.append((mu-I[:,d0]).T)
 elif b==2:C.extend((mu.T,I[:,d0].T))
 V=sorted(range(d),key=lambda j:((j not in S)if k>=3 else (j in S),j==0,j))[:q];C.extend((I[:,d0]-I[:,d+j]).T for j in V)
 A,B=Matrix.vstack(*R),Matrix.vstack(*C);assert B.rank()==w;return A,B

def run(d,kk,ww,path,opt=True):
 t0=time.monotonic();n=2*d;P=[];W=[]
 for k,(a,b)in enumerate(zip(kk,ww,strict=True)):
    Q=candidates(d,a,b)
    if not opt:
        Q=sorted(Q,key=lambda z:z[3],reverse=True)
    # Keeping rank d on the next row space is required when the
    # previous column space occupies its complete high-coordinate tail.
    Q=[z for z in Q if z[2]!='zero-sum' or kk[(k+1)%3]<d]
    v=Q[0];W.append(v);P.append(geometry(d,a,b,v))
 R=[set(range(k))for k in kk];C=[];G=[]
 for i in range(3):
    r=(P[i][0]*P[i-1][1].T).rank();w=ww[i-1];k=kk[i];Z=set(range(r))|set(range(k,k+w-r));C.append(Z);assert max(Z)<n and len(Z)==w
    G.append(basis(P[i][0],P[i-1][1],R[i],Z))
 M=[{a*n+b for a,b in product(R[i],C[(i+1)%3])}for i in range(3)];D,V=transfer(Path(path),G,M);price=[q[0]for q in W];rank0=rank_even(n);assert D['rank']<=rank0-sum(price),(D,price)
 lab=hashlib.sha256(json.dumps([kk,ww,opt]).encode()).hexdigest()[:10];S=f'{n}x{n}x{n}_m{D["rank"]}_Q_B-EVEN-STAR-TRADEOFF-{lab}';P0=archival(n,V,S,M);D.update(shape=[n]*3,physical=P0,widths=ww,stars=kk,plans=W,guaranteed=rank0-sum(price),phase_guaranteed_omissions=price,A_holes=sorted(M[0]),B_holes=sorted(M[1]),C_holes=sorted(M[2]),gauge=[[[str(t)for t in V]for V in W.tolist()]for W in G],seconds=time.monotonic()-t0);Path(S+'-certificate.json').write_text(json.dumps(D,indent=2)+'\n');print({k:v for k,v in D.items()if k not in ('A_holes','B_holes','C_holes','gauge')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),tuple(map(int,sys.argv[3].split(','))),sys.argv[4],'--conservative'not in sys.argv)
