#!/usr/bin/env python3
"""Degree-bounded realization of a certified implicit width reduction."""
from speedup import H,K,t,src,val,unit,invert,transpose,mul,inverse_basis,eye,verify,basis_mod,eval_mod
from simultaneous import lead_cols
from strassen_closed import cols,rows,mat_sub,fe,T
from itertools import product,combinations
import json,sys,random,sympy as sp,time
P=65521

def unit_minor(M,k,rr):
    m=len(M);n=len(M[0]);Q=lead_cols(M)
    for it in range(50):
        cc=list(range(n));bb=list(range(m))
        if it:rr.shuffle(cc);rr.shuffle(bb)
        if it%6==5:
            try:Q=[[eval_mod(u,2+it%11,P)for u in c]for c in transpose(M)]
            except ValueError:continue
        J=basis_mod(Q,cc,P)[:k]
        if len(J)!=k:continue
        I=basis_mod([[Q[j][i]for j in J]for i in range(m)],bb,P)[:k]
        if len(I)!=k:continue
        Ai,d=invert(cols(rows(M,I),J))
        if unit(d):return I,J,Ai,d
    return None

def build(z,L):
    label=z['label'];_,W,T0=src(label);order=z['orientation'];W=[tuple(P[i]for i in order)for P in W]
    tgt={tuple(I[i]for i in order):v for I,v in T0.items()}
    n=z['flattening_shape'];r=len(W);ss=z['paid_rank'];rr=random.Random(9380);tt=time.monotonic()
    I=z['common_basis'];J=z['updated_gates'];k=len(J);E=[i for i in range(r)if i not in I+J]
    A=[[P[0].get(i,K.zero)for P in W]for i in range(n)]
    B=[[P[1].get(i,K.zero)for P in W]for i in range(n)]
    Ai,_=invert(cols(A,I));Bi,_=invert(cols(B,I));U=mul(Ai,cols(A,J+E));V=mul(Bi,cols(B,J+E))
    u,v=cols(U,list(range(k))),cols(V,list(range(k)))
    ue,ve=cols(U,list(range(k,k+len(E)))),cols(V,list(range(k,k+len(E))))
    lam=[fe(sp.sympify(s,locals={'t':T}))for s in z['base_dual']]
    piv=z['pivots'];eps=t**L
    lm=lambda X,ll:[[ll[i]*a for a in row]for i,row in enumerate(X)]
    M0=mul(mul(transpose(v),lm(ue,lam)),mul(transpose(ve),lm(u,lam)))
    C0=[[v[i][a]*u[i][b]for i in piv]for a,b in product(range(k),repeat=2)if a!=b]
    Ci,dt=invert(C0);assert unit(dt)
    corr=mul(Ci,[[M0[a][b]]for a,b in product(range(k),repeat=2)if a!=b])
    lamp=lam[:]
    for i,c in zip(piv,corr):lamp[i]+=eps*c[0]
    diag0=mul(transpose(v),lm(u,lam))
    correction=mul(transpose(v),lm(u,lamp))
    diagP=mat_sub(correction,[[e*eps for e in row]for row in M0])
    assert not any(diagP[a][b]for a,b in product(range(k),repeat=2)if a!=b)
    weights0=[K.zero]*r;weights=[K.zero]*r
    for i,z0 in zip(I,range(n)):
        weights0[i]=1/lam[z0]
        weights[i]=1/lamp[z0]
    for j,z0 in enumerate(J):
        weights0[z0]=-1/diag0[j][j];weights[z0]=-1/diagP[j][j]
    for j in E:weights[j]=eps
    def matrix(d):return mul([[d[j]*row[j]for j in range(r)]for row in A],transpose(B))
    M=matrix(weights);C=matrix(weights0)
    print(label,'complete materializer weighted slice ready',L,round(time.monotonic()-tt,3),flush=True)
    Q=unit_minor(C,ss,rr);assert Q
    ds,cs,_,_=Q
    Ci,det=invert(cols(rows(M,ds),cs));assert unit(det)
    AA=cols(M,cs);BB=transpose(mul(Ci,rows(M,ds)))
    residual=mat_sub(M,mul(AA,transpose(BB)))
    residual_val=min((val(x)for U0 in residual for x in U0 if x),default=1000000)
    print(label,'Schur approximation remainder valuation',residual_val,'elapsed',round(time.monotonic()-tt,3),flush=True)
    A=[x+y for x,y in zip(A,AA)];B=[x+y for x,y in zip(B,BB)]
    full=weights+[-K.one]*ss;N=len(full);d=N-2*n
    def null(X,inv):
        rem=[j for j in range(N)if j not in I];U0=mul(inv,cols(X,rem));Y=[]
        for j,k0 in enumerate(rem):
            y=[K.zero]*N;y[k0]=K.one
            for a,p0 in enumerate(I):y[p0]=-U0[a][j]
            Y.append(y)
        return Y
    X=null(B,Bi);Y=null(A,Ai)
    wdiv=lambda V:[[u/v for u,v in zip(row,full)]for row in V]
    G=mul(wdiv(X),transpose(Y));P0=unit_minor(G,d,rr);assert P0
    ii,jj,Z,det=P0;X=mul(Z,wdiv(rows(X,ii)));Y=wdiv(rows(Y,jj))
    ax=min(val(v)for U0 in X for v in U0 if v);by=min(val(v)for U0 in Y for v in U0 if v)
    ea,eb,ec=[min(val(v)for S in W for v in S[i].values()if v)for i in range(3)]
    ka=max(1,-ax-eb-ec+1);kb=max(1,-by-ea-ec+1)
    ka=max(ka,1-kb-ax-by-ec)
    print(label,'input rescale',ka,kb,'remaining error',residual_val-ka-kb,'elapsed',round(time.monotonic()-tt,3),flush=True)
    assert residual_val>ka+kb
    z0=t**(-ka-kb);xa=t**ka;yb=t**kb;W1=[]
    for j in range(N):
        A0={i:A[i][j]for i in range(n)if A[i][j]};B0={i:B[i][j]for i in range(n)if B[i][j]}
        A0.update({n+i:xa*v[j]for i,v in enumerate(X)if v[j]})
        B0.update({n+i:yb*v[j]for i,v in enumerate(Y)if v[j]})
        C=dict(W[j][2])if j<r else {}
        C[n]=z0*full[j]
        W1.append([A0,B0,C])
    shape=[n+d,n+d,n+1];target={**tgt,**{(n+i,n+i,n):1 for i in range(d)}}
    C,con=verify(W1,shape,target)
    out=dict(source=label,orientation=order,source_shape=[n]*3,source_slots=r,paid_slice=ss,recovered_slice=d,actual_dimensions=shape,slots=N,all_leading_equations=shape[0]*shape[1]*shape[2],coefficient_contributions=con,pivot=I,terms=C,target=[[i,j,k,w]for (i,j,k),w in sorted(target.items())],epsilon_power=L)
    path=H/f'speedup-{label}-reduced-{"".join(map(str,order))}.json';path.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('VERIFIED MATERIALIZED LOWER WIDTH',path.name,'all coefficients',out['all_leading_equations'],flush=True)

if __name__=='__main__':build(json.loads((H/sys.argv[1]).read_text()),int(sys.argv[2]))
