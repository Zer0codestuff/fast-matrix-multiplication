#!/usr/bin/env python3
"""Exact physical matrix and algebra controls; no floating point."""
import json
from itertools import product, combinations
import sympy as s
I=s.I
Q=s.Rational
counts={}
def ck(key,x):
    assert x, key
    counts[key]=counts.get(key,0)+1
def same(key,M,N):
    ck(key,M.shape==N.shape)
    for x in M-N:
        ck(key,x.expand()==0)
def psd(key,M):
    ck(key,M==M.H)
    n=M.rows
    # Matrices tested here have order at most 4 or split physical 2x2 support.
    for r in range(1,n+1):
        for J in combinations(range(n),r):
            ck(key,M.extract(J,J).det().expand()>=0)
def diag(*xs):return s.diag(*xs)
def block(A,J,L=None):
    return A.extract(J,J if L is None else L)
def pairs(a,b,t):
    # T=A+iB is real nonsymmetric, with exact positive modulus X.
    c=(abs(a)+abs(b))*t/(1-t*t)
    T=s.Matrix([[a,c],[-c,b]])
    S=T.T*T
    v=abs(T.det())
    den=s.sqrt(s.trace(S)+2*v)
    ck('rational_modulus_denominator',den.is_Rational and den>0)
    X=(S+v*s.eye(2))/den
    psd('physical_modulus_positive',X)
    same('physical_modulus_square',X*X,S)
    return T,X
for signs in product([-1,1],repeat=4):
    for exp in [5,8,11]:
        t=Q(1,2**exp)
        specs=[(Q(signs[0],4),Q(signs[1],32)),
               (Q(signs[2],8),Q(signs[3],2**(exp+3))),
               (Q(signs[1],16),Q(signs[2],2**(exp+2)))]
        tx=[pairs(a,b,t) for a,b in specs]
        T=s.diag(*(z[0] for z in tx)); X=s.diag(*(z[1] for z in tx))
        n=T.rows
        A=(T+T.H)/2; B=(T-T.H)/(2*I)
        p=[abs(A[i,i]) for i in range(n)]
        P=diag(*p); B2=B*B
        same('physical_square_expansion',X*X,A*A+B2+I*(A*B-B*A))
        D=X-P
        eps=max(sum(abs(D[i,j]) for j in range(n)) for i in range(n))
        ck('nonzero_error',0<eps<1)
        R=P+eps*s.eye(n); K=R-X
        d=max(sum(abs(K[i,j]) for j in range(n)) for i in range(n))
        ck('d_proxy_positive',d>0)
        K2=K*K
        for a in range(0,n,2):
            J=[a,a+1]
            psd('physical_defect_psd',block(K,J))
            psd('physical_defect_proxy',block(d*K-K2,J))
        same('literal_unshifted_identity',B2+I*(A*B-B*A),K2-R*K-K*R+2*eps*P+eps*eps*s.eye(n))
        # Rational proxy d >= ||K|| preserves every local inequality and guard.
        H=R-d*s.eye(n)/2
        a0=3*d/4
        if d<=4*eps/3: continue
        bands={}
        low=[]
        for j,v in enumerate(p):
            if v<a0:
                low.append(j); continue
            k=0
            while v>=2**(k+1)*a0:k+=1
            bands.setdefault(k,[]).append(j)
        def local(aidx,J):
            a=2**aidx*a0
            m=len(J); IE=s.eye(m)
            h=[H[j,j] for j in J]
            W=block(B2,J); V=block(B,J); KK=block(K,J)
            HE=block(H,J); AE=block(A,J)
            ck('local_band_guard',a>eps and min(h)>=a/3 and max(h)<=5*a)
            C=s.Matrix(m,m,lambda x,y:V[x,y]/(h[x]+h[y]))
            LW=s.Matrix(m,m,lambda x,y:W[x,y]/(h[x]+h[y]))
            same('actual_sylvester_V',HE*C+C*HE,V)
            same('actual_sylvester_W',HE*LW+LW*HE,W)
            cross=[j for j in range(n) if j not in J]
            F=block(B,J,cross)
            same('actual_full_square_leak',W-V*V,F*F.H)
            # PSD tests are decomposed on the actual independent physical pairs.
            eta=9*eps*a; k=a/3
            E1=eta*IE-(HE*KK+KK*HE+W+I*(AE*V-V*AE))
            E2=LW-2*C*HE*C
            E3=4096*eps*a*IE-KK*KK
            E4=4096*eps*a*IE-V*V
            E5=640**2*eps*a**3*IE-W*W
            for z in range(0,n,2):
                U=[z0 for z0,v0 in enumerate(J) if v0 in [z,z+1]]
                if U:
                    for key,M in [('local_raw_inequality',E1),('local_positive_gram',E2),('local_K_norm',E3),('local_B_norm',E4),('local_full_square_norm',E5)]:
                        psd(key,block(M,U))
        for j,J in bands.items():
            local(j,J)
            if j+1 in bands:
                local(j,J+bands[j+1])
        for i,j in product(bands,bands):
            if i<j+2: continue
            F=bands[i]; J=bands[j]
            ai,aj=2**i*a0,2**j*a0
            Z=block(B,F,J)
            Y=block(K2-R*K-K*R-B2,F,J)
            same('physical_separated_commutator',I*(block(A,F)*Z-Z*block(A,J)),Y)
            for x,ix in enumerate(F):
                for y,jy in enumerate(J):
                    ck('separated_label_guard',abs(A[ix,ix]-A[jy,jy])>=ai/2)
                    ck('actual_entry_inverse',Z[x,y]==Y[x,y]/(I*(A[ix,ix]-A[jy,jy])))
            Gram=Z.H*Z
            # fourth power of the squared norm target.
            psd('actual_far_block_bound',4096**4*eps**2*ai*aj*s.eye(len(J))-Gram*Gram)
        # Dense rational (complex unitary) coordinate change of a real 2x2 bank.
        U=s.Matrix([[Q(3,5),I*Q(4,5)],[I*Q(4,5),Q(3,5)]])
        same('actual_complex_unitary',U.H*U,s.eye(2))
        t0,x0=tx[0]
        T0=U*t0*U.H; X0=U*x0*U.H
        A0=(T0+T0.H)/2; B0=(T0-T0.H)/(2*I)
        E0=U*diag(1,0)*U.H; F0=s.eye(2)-E0
        same('dense_physical_modulus_square',X0*X0,T0.H*T0)
        same('dense_actual_reducing_projection',A0*E0,E0*A0)
        same('dense_full_square_leak',E0*B0*B0*E0-(E0*B0*E0)**2,E0*B0*F0*B0*E0)
# Sign-polar construction supplies true nontrivial PSD X and opposite-sign interactions.
for k in range(1,41):
    a=Q(1,2); b=Q(1,2**((k%7)+3)); c=b*Q(1,k+3)
    X=s.Matrix([[a,c],[c,b]]); S=diag(1,-1); T=S*X
    A=(T+T.H)/2; B=(T-T.H)/(2*I); P=diag(a,b)
    psd('sign_polar_modulus',X); same('sign_polar_square',X*X,T.H*T)
    same('sign_polar_defect',P+c*s.eye(2)-X,s.Matrix([[c,-c],[-c,c]]))
    same('sign_polar_actual_imag_square',B*B,c*c*s.eye(2))
# Exact rational points on the unit circle, actual one-sided defect and sharpness.
for k in range(2,513):
    t=Q(1,k)
    a=(1-t*t)/(1+t*t); b=2*t/(1+t*t); e=1-a
    ck('scalar_circle',a*a+b*b==1 and a>0 and e>0)
    ck('scalar_sharp',b*b==2*e-e*e)
ck('geometric_half',Q(3,4)**2< Q(1,2) if False else Q(3,4)**2>Q(1,2))
# sum 2^-j/2 < 4 and sum 2^-j/4 < 7 via polynomial comparisons.
ck('geometric_half_exact',Q(3,4)**2>Q(1,2))
ck('geometric_quarter_exact',Q(6,7)**4>Q(1,2))
ck('total_constant',2*2572+768+4096*49<2**18)
print(json.dumps({'exact_controls':sum(counts.values()),'individual':counts},sort_keys=True,indent=2))
