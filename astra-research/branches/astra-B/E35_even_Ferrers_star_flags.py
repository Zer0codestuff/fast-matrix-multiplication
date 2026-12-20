"""Simultaneous even-LITA Ferrers masks, paired row rays and column flags."""
from pathlib import Path
from itertools import product
import sys,json,time,hashlib
from sympy import eye,Matrix
from E35_even_gauge_control_materialize import transfer
from E35_three_defect_triple_star_masks import archival
from scout_even_LITA_shared_star_outer import rank_even
from E35_even_star_tradeoff import candidates


def basis(d,k,V):
    n=2*d;I=eye(n);A=Matrix.vstack(*[(I[:,h]+I[:,d+h]).T for h in range(1,k+1)]) if k else Matrix.zeros(0,n);G=[None]*n;matched={}
    for i,c in enumerate(V):
        q=A*c;active=[h for h,z in enumerate(q)if z];assert len(active)<=1
        if active:
            h=active[0]
            if h in matched:c-=q[h]*matched[h]
            else:assert i==h;c/=q[h];matched[h]=c
        assert all((A*c)[j]==int(i==j)for j in range(k));G[i]=c
    for i in range(k):
        if G[i] is None:G[i]=I[:,d+i+1]
    U=[g for g in G if g is not None];free=[i for i,w in enumerate(G)if w is None]
    for c in A.nullspace():
        if not free:break
        if Matrix.hstack(*U,c).rank()>len(U):U.append(c);G[free.pop(0)]=c
    H=Matrix.hstack(*G);assert abs(H.det())==1;assert A*H==I[:k,:]
    D=H.inv()
    for i,v in enumerate(V):assert not any((D*v)[j]for j in range(i+1,n))
    return H


def price(d,W,V):
    k=len(W);assert all(h<=w for h,w in enumerate(W,1));Q={i:d+j for j,i in enumerate(V)}
    U=sum(2*min(w,d-1)for w in W)
    L=sum(sum(j!=h and Q[j]<=w for j in V)for h,w in enumerate(W,1));K=sum(i!=j and i in Q and Q[i]<=min(W[i-1],W[j-1])for i,j in product(range(1,k+1),repeat=2));rev=int(k==d-1 and min(W)>=d-1)
    return U,L,K,rev


def run(d,WW,path):
    t0=time.monotonic();n=2*d;I=eye(n);M=[];C=[];E=[]
    for k,W in enumerate(WW):
        assert 1<=len(W)<=d-1 and min(W)>=1 and max(W)<=2*d-1
        q=max(0,max(W)-d+1);V=tuple(range(1,q+1))if q<d else (*range(1,d),0);assert len(V)==q
        F0=[I[:,j]-I[:,0]for j in range(1,d)];F0.extend(I[:,0]-I[:,d+j]for j in V);F0=F0[:max(W)];assert len(F0)==max(W)and Matrix.hstack(*F0).rank()==len(F0)
        C.append(F0);E.append(price(d,W,V));M.append({a*n+b for a,w in enumerate(W)for b in range(w)})
    G=[basis(d,len(WW[k]),C[k-1])for k in range(3)];D,V=transfer(Path(path),G,M);r0=rank_even(n);guar=r0-sum(sum(a)for a in E);assert D['rank']<=guar,(D,E)
    rect=[]
    for W in WW:
        best=max(max(q[0]for q in candidates(d,sum(x>=w for x in W),w))for w in set(W));rect.append(best)
    lab=hashlib.sha256(json.dumps(WW).encode()).hexdigest()[:10];S=f'{n}x{n}x{n}_m{D["rank"]}_Q_B-EVEN-STAR-FERRERS-FLAGS-{lab}';P0=archival(n,V,S,M);D.update(shape=[n]*3,physical=P0,width_profiles=WW,guaranteed=guar,exact_tagged_phase_counts=E,rectangular_certificate_price=r0-sum(rect),rectangular_per_phase_caps=rect,A_holes=sorted(M[0]),B_holes=sorted(M[1]),C_holes=sorted(M[2]),gauge=[[[str(t)for t in V]for V in W.tolist()]for W in G],seconds=time.monotonic()-t0);Path(S+'-certificate.json').write_text(json.dumps(D,indent=2)+'\n');print({k:v for k,v in D.items()if k not in ('A_holes','B_holes','C_holes','gauge')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(tuple(map(int,z.split(',')))for z in sys.argv[2].split(':')),sys.argv[3])
