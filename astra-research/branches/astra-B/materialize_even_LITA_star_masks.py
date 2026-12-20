"""Physical replay of even LITA shared upper/lower/boundary star rebates."""
from pathlib import Path
from itertools import product
import sys,json,time,hashlib
from sympy import eye,Matrix,Rational
from E35_even_gauge_control_materialize import basis,transfer
from E35_three_defect_triple_star_masks import archival
from scout_even_LITA_shared_star_outer import rebate


def chart(d,k,w):
 n=2*d;I=eye(n);L=0
 if not w:
    assert k==0;return Matrix.zeros(0,n),Matrix.zeros(0,n),[],[],[]
 S=list(range(1,1+k))if k<d else list(range(d));assert k<=d and (k<=w or w==d-1 and k==d)
 R=[(I[:,h]+I[:,h+d]).T for h in S];mu=sum((I[:,j]-I[:,d+j]for j in range(d)),Matrix.zeros(n,1))*Rational(1,2*(d-2));
 if w<=d-1:
    U=list(range(1,w+1));V=[]
    assert set(S)<=(set(U)|{L});C=[(I[:,j]-I[:,L]).T for j in U]
 else:
    U=list(range(1,d));C=[(I[:,j]-I[:,L]).T for j in U];V=[]
    if w==d:C.append((mu-I[:,L]).T)
    else:
        C.extend((mu.T,I[:,L].T))
        V=sorted(range(d),key=lambda j:((j not in S)if k>=3 else (j in S),j==0,j))[:w-d-1];C.extend((I[:,L]-I[:,d+j]).T for j in V)
 assert len(C)==w and Matrix.vstack(*C).rank()==w
 return (Matrix.vstack(*R) if R else Matrix.zeros(0,n)),Matrix.vstack(*C),S,U,V

def run(d,kk,ww,path):
 t0=time.monotonic();n=2*d;P=[chart(d,k,w)for k,w in zip(kk,ww,strict=True)];
 R=[set(range(k))for k in kk];C=[];G=[]
 for i in range(3):
    r=(P[i][0]*P[i-1][1].T).rank();w=ww[i-1];k=kk[i];Z=set(range(r))|set(range(k,k+w-r));C.append(Z);assert max(Z)<n and len(Z)==w
    G.append(basis(P[i][0],P[i-1][1],R[i],Z))
 M=[{a*n+b for a,b in product(R[i],C[(i+1)%3])}for i in range(3)];D,V=transfer(Path(path),G,M);price=[rebate(d,k,w)[0]for k,w in zip(kk,ww,strict=True)];rank0=(n**3+9*n*n+17*n+12)//3;assert D['rank']<=rank0-sum(price),(D,price)
 lab=hashlib.sha256(json.dumps([kk,ww]).encode()).hexdigest()[:10];S=f'{n}x{n}x{n}_m{D["rank"]}_Q_B-EVEN-LITA-SHARED-STARS-{lab}';P0=archival(n,V,S,M);D.update(shape=[n]*3,physical=P0,widths=ww,stars=kk,guaranteed=rank0-sum(price),phase_guaranteed_omissions=price,A_holes=sorted(M[0]),B_holes=sorted(M[1]),C_holes=sorted(M[2]),gauge=[[[str(t)for t in V]for V in W.tolist()]for W in G],seconds=time.monotonic()-t0);Path(S+'-certificate.json').write_text(json.dumps(D,indent=2)+'\n');print({k:v for k,v in D.items()if k not in ('A_holes','B_holes','C_holes','gauge')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))),tuple(map(int,sys.argv[3].split(','))),sys.argv[4])
