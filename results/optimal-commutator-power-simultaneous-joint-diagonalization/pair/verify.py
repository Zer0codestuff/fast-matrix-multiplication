import sympy as s
import random,json
from collections import Counter
R=s.Rational; I=s.I; rng=random.Random(3271110); K=Counter()
def norm2(A): return s.expand(sum(s.conjugate(x)*x for x in A))
def dot(A,B): return s.expand((A.conjugate().T*B)[0])
def eq(a,b,label):
    assert s.expand(a-b)==0,(label,a,b)
    K[label]+=1
def mat(A,B,label):
    assert A.shape==B.shape
    for a,b in zip(A,B): eq(a,b,label)
def le(a,b,label):
    assert s.expand(b-a)>=0,(label,a,b)
    K[label]+=1
# Exact smooth partition dilation: rational normalized two-hat values.
for case in range(24):
    n=3+case%4; h=R(1,3+case%3)
    x=[]; hats=[]
    for i in range(n):
        j=rng.randrange(-2,3); a,b=rng.choice([(3,4),(5,12),(8,15),(7,24),(0,1),(1,0)])
        r=R(b,a+b); x.append((j+r)*h)
        z=s.sqrt(a*a+b*b); hats.append({j:R(a,z),j+1:R(b,z)})
    keys=sorted({j for D in hats for j,v in D.items() if v})
    X=s.diag(*x); Y=s.zeros(n)
    for i in range(n):
        for j in range(i,n):
            v=R(rng.randrange(-4,5),16*n)+I*R(rng.randrange(-4,5) if i<j and case%2 else 0,16*n)
            Y[i,j]=v;Y[j,i]=s.conjugate(v)
    J=[]; blocks=[]; al=[]
    for j in keys:
        inds=[i for i in range(n) if hats[i].get(j,0)]
        J.append(s.Matrix(len(inds),n,lambda k,i:hats[i].get(j,0) if i==inds[k] else 0))
        blocks.append(Y.extract(inds,inds)); al.extend([max(-1,min(1,j*h))]*len(inds))
    J=s.Matrix.vstack(*J); Xt=s.diag(*al); Yt=s.diag(*blocks)
    mat(J.conjugate().T*J,s.eye(n),"physical_isometry")
    mat(Xt*Yt,Yt*Xt,"commuting_dilation")
    le(norm2(Xt*J-J*X),n*h*h,"X_energy_bound")
    le(norm2(Yt*J-J*Y),16*norm2(X*Y-Y*X)/(h*h),"Y_energy_bound")
    for a in range(n):
        for b in range(n):
            le(sum((hats[a].get(j,0)-hats[b].get(j,0))**2 for j in keys),16*(x[a]-x[b])**2/h**2,"hat_lipschitz")
    T=Xt+I*Yt; Z=X+I*Y; C=J.conjugate().T*T*J; M=J.conjugate().T*T.conjugate().T*T*J
    phi=s.expand(s.trace(M)-norm2(C))
    eq(phi,norm2((s.eye(J.rows)-J*J.conjugate().T)*T*J),"dilation_defect")
    le(phi,norm2(T*J-J*Z),"dilation_defect_bound")
# Real and complex rational Parseval frame, physical greedy rounding, exact low-rank updates.
for case in range(12):
    n=3+case%2; m=2*n; V=s.eye(m)
    for t in range(m):
        a,b=rng.sample(range(m),2); co,si=rng.choice([(R(3,5),R(4,5)),(R(5,13),R(12,13)),(R(8,17),R(15,17))]); ph=I if case%2 and t%2 else 1
        G=s.eye(m);G[a,a]=G[b,b]=co;G[a,b]=si*ph;G[b,a]=-si*s.conjugate(ph)
        V=(V*G).applyfunc(s.expand)
    U=V[:n,:]; labels=[R(rng.randrange(-4,5),5)+I*R(rng.randrange(-4,5),5) for j in range(m)]
    D=s.diag(*labels); C=(U*D*U.conjugate().T).applyfunc(s.expand); M=(U*s.diag(*[s.expand(s.conjugate(v)*v) for v in labels])*U.conjugate().T).applyfunc(s.expand)
    mat(U*U.conjugate().T,s.eye(n),"parseval")
    Q=s.eye(n); N=s.zeros(n); loss=0; r0=case%3; initial=s.expand(s.trace(M)-norm2(C)); H=lambda r:sum(R(1,j) for j in range(r0+1,r+1))
    for r in range(n,r0,-1):
        B=(Q*C*Q).applyfunc(s.expand); MQ=(Q*M*Q).applyfunc(s.expand); W=(Q*U).applyfunc(s.expand); BW=(B*W).applyfunc(s.expand); BSW=(B.conjugate().T*W).applyfunc(s.expand); MW=(MQ*W).applyfunc(s.expand)
        phi=s.expand(s.trace(Q*M)-norm2(B)); eq(sum(norm2(BW[:,j]-labels[j]*W[:,j]) for j in range(m)),phi,"frame_identity")
        eq(sum(norm2(BSW[:,j]-s.conjugate(labels[j])*W[:,j]) for j in range(m)),phi,"adjoint_frame_identity")
        ea=eb=ep=0; candidates=[]; eproj=s.zeros(n)
        for j in range(m):
            u=W[:,j]; t=norm2(u)
            if not t: continue
            P=(u*u.conjugate().T/t).applyfunc(s.expand); q=(Q-P).applyfunc(s.expand); diag=dot(u,C*u)/t
            a=s.expand(norm2(BW[:,j])/t-s.conjugate(diag)*diag); b=s.expand(norm2(BSW[:,j])/t-s.conjugate(diag)*diag)
            ph=s.expand(s.trace(q*M)-norm2(q*C*q))
            eq(ph,phi-dot(u,MW[:,j])/t+norm2(BW[:,j])/t+norm2(BSW[:,j])/t-s.conjugate(diag)*diag,"potential_update")
            le(0,a,"positive_residual");le(0,b,"positive_residual")
            ea+=t*a/r;eb+=t*b/r;ep+=t*ph/r;eproj=(eproj+t*P/r).applyfunc(s.expand)
            candidates.append((s.expand(a+b+2*H(r-1)*ph),j,P,q,a,b,diag,ph))
        mat(eproj,Q/r,"isotropic_choice")
        le(ea,phi/r,"mean_row");le(eb,phi/r,"mean_col");eq(ep,(1-R(1,r))*phi+ea,"expected_potential");le(ep,phi,"nonincrease")
        score,j,P,q,a,b,diag,ph=min(candidates,key=lambda v:v[0]);le(score,2*H(r)*phi,"greedy_potential")
        u=W[:,j]; t=norm2(u); Wnew=W-P*W
        for L,LW in [(B,BW),(B.conjugate().T,BSW),(MQ,MW)]:
            actual=(s.eye(n)-P)*(LW-(L*u)*(u.conjugate().T*W)/t)
            mat(actual,q*L*q*Wnew,"low_rank_array_update")
        Q=q; loss+=a+b; N=(N+diag*P).applyfunc(s.expand)
    le(loss,2*H(n)*initial,"telescoping_loss")
    for j in range(n):
        u=Q[:,j]; t=norm2(u)
        if not t:continue
        P=(u*u.conjugate().T/t).applyfunc(s.expand); N=(N+dot(u,C*u)/t*P).applyfunc(s.expand);Q=(Q-P).applyfunc(s.expand)
    mat(Q,s.zeros(n),"completed_basis")
    mat(N*N.conjugate().T,N.conjugate().T*N,"actual_normal_output")
    le(norm2(C-N),2*H(n)*initial+2*r0,"actual_rounding_loss")
# Exact harmonic cutoff guard and sharp lower scaling homogeneity.
for n in range(1,101):
    for d in [R(1,10000),R(1,100),R(1,7),R(1,2),R(7,8)]:
        r0=int(n*d); H=sum(R(1,j) for j in range(r0+1,n+1))
        cap=1; steps=0
        while cap<2/d:cap*=2;steps+=1
        le(H,1+steps,"cutoff_log_guard")
        le(r0,n*d,"cutoff_rank")
print(json.dumps({"checks":dict(sorted(K.items())),"total":sum(K.values())},sort_keys=True,indent=2))
