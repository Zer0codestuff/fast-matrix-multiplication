"""Certify all three border-pencil replacements over the rational function field."""
from itertools import product,permutations
from pathlib import Path
from functools import reduce
import json,sys
from sympy import symbols,Poly,QQ, factor, Matrix,cancel,eye
from C22_symbolic_six import K,m,zero,one,E_labels,E_symbolic,basis_pivots,Joint,coords,co,decode,dot,inverse_det,C

def chart(data,pivots=None):
    B=[];cc=[];P=[]
    for r in data:
        x=r.copy();c={}
        for k,v in enumerate(B):
            a=x.get(P[k],zero)
            if a:
                c[k]=a
                for j,q in v.items():
                    y=x.get(j,zero)-a*q
                    if y:x[j]=y
                    else:x.pop(j,None)
        if x:
            j=min(x);a=x[j];
            if pivots is not None:pivots.append(a)
            P.append(j);c[len(B)]=a;B.append({h:q/a for h,q in x.items()})
        cc.append(c)
    return B,cc

def mul(A,B):return [[dot(a,b) for b in zip(*B)] for a in A]

def negs(n):
    for P0 in permutations(range(n)):
        e=sum(P0[i]>P0[j] for i in range(n) for j in range(i+1,n))
        yield (-1)**e,P0

def det(A):
    return sum((s*reduce(lambda x,y:x*y,(A[i][j] for i,j in enumerate(P))) for s,P in negs(len(A))),zero)

def expression(poly):return cancel(poly.as_expr())

def run(k):
    d=14;L,R=basis_pivots(d,k);V=E_labels(d);G=[Joint([E_symbolic(V[i],d) for i in P],ax) for ax,P in [(0,L),(2,R)]];M=[]
    lmb=symbols('λ');mm=symbols('m');
    for r in (0,2,3):
        S=[('boundary',(r,),z) for z in [14,16,15,23,0]];bs=[];hs=[];pivots=[]
        for a in (2,0,1):
            B=[]
            for T in S:
                H={}
                for u,v in coords(T,a) if a!=1 else coords(T,2):
                    # For B, both legs are full: add all fixed coordinates on the second leg.
                    Y=[v] if a!=1 else [(h,j) for h in range(2) for j in range(6)]+[v]
                    for v0 in Y:
                        H[u,v0]= G[a//2].linear(T,u,v0) if a!=1 else co(0,a,T,u,v0)
                B.append({k:v for k,v in H.items() if v})
            H,K0=chart(B,pivots);bs.append(H);hs.append(K0)
        sh=list(map(len,bs));assert sh==[2,4,4],(r,sh)
        U=[[[zero for _ in range(4)] for _ in range(4)] for _ in range(2)]
        for i in range(5):
            for (p,a),(q,b),(j,c) in product(*(h[i].items() for h in hs)):U[p][q][j]+=a*b*c
        A,B=U;P=Matrix([[A[i][j].as_expr()+lmb*B[i][j].as_expr() for j in range(4)] for i in range(4)])
        pp=factor(cancel(P.det()));val=None
        for alpha in range(5):
            W=[[a+alpha*b for a,b in zip(x,y)] for x,y in zip(A,B)];p0=det(W)
            if p0:val=alpha;break
        assert val is not None
        Wi,dd=inverse_det(W);X=mul(Wi,B);XX=Matrix([[a.as_expr() for a in r0] for r0 in X]);poly=Poly(XX.charpoly(lmb).as_expr(),lmb,domain=QQ.frac_field(mm));roots=poly.ground_roots();assert sum(roots.values())==4,(r,roots);
        for lam,e in roots.items():
            L=K.from_expr(lam);Q=[{j:x-L*int(i==j) for j,x in enumerate(row) if x-L*int(i==j)} for i,row in enumerate(X)];bs0,_=chart(Q);assert 4-len(bs0)==e
        pole_free=[]
        for g in pivots+[dd]:
            fr=g.as_expr();a0,b0=fr.as_numer_denom();
            for k0 in (a0,b0):assert not any(x.is_Integer and x>=5 for x in Poly(k0,mm).ground_roots()),(r,fr)
            pole_free.append(str(factor(fr)))
        AA=[[one if i==j else zero for j in range(4)] for i in range(4)]
        for root in roots:
            lam=K.from_expr(root);AA=mul(AA,[[v-lam*int(i==j) for j,v in enumerate(row)] for i,row in enumerate(X)])
        assert not any(v for row in AA for v in row)
        result=dict(site=r,dim=sh,chart_pivots=pole_free,squarefree_annihilator=[str(v) for v in roots],det_pencil=str(pp),regular_parameter=val,det_regular_slice=str(factor(dd.as_expr())),eigenvalues={str(k):v for k,v in roots.items()})
        M.append(result);print(result,flush=True)
    (C/f'C-FMM-26-symbolic-pencils-k{k}.json').write_text(json.dumps(M,indent=2)+'\n')

if __name__=='__main__':run(int(sys.argv[1]))
