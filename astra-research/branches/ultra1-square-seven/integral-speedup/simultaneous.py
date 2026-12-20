#!/usr/bin/env python3
"""Multiple simultaneous, full-support unit slice decrements."""
from speedup import H,K,t,src,val,unit,integral_lead,nz,eye,invert,transpose,basis_mod,jet,eval_mod,mul
from itertools import combinations,product
from collections import Counter
import random,time,json,sys

P=65521

def cheapdet(A):
    return invert(A)

def lead_cols(A,p=P):
    V=transpose(A);Z=[]
    for col in V:
        q=min((val(u)for u in col if u),default=0)
        Z.append([0 if not u or val(u)>q else int(integral_lead(u))%p for u in col])
    return Z

def seeds(A,B,rr,maxbases,maxtrials):
    n,r=len(A),len(A[0]);seen=set();ok=0;Z,W=lead_cols(A),lead_cols(B)
    for k in range(maxtrials):
        u=list(range(r))
        if k:rr.shuffle(u)
        if k%4==0:X=[[eval_mod(q,2+k%17,P)for q in row]for row in transpose(A if k%8==0 else B)]
        else:X=Z if k%2 else W
        I=tuple(sorted(basis_mod(X,u,P)))
        if len(I)!=n or I in seen:continue
        seen.add(I)
        Ai,ad=cheapdet([[row[j]for j in I]for row in A])
        if not unit(ad):continue
        Bi,bd=cheapdet([[row[j]for j in I]for row in B])
        if not unit(bd):continue
        I0=[j for j in range(r)if j not in I]
        U=mul(Ai,[[row[j]for j in I0]for row in A])
        V=mul(Bi,[[row[j]for j in I0]for row in B])
        yield I,I0,U,V,ad,bd
        ok+=1
        if ok>=maxbases:break

def solve(C,diag,rr,lim=15,steps=400):
    m=len(C);n=len(C[0]);Z=lead_cols(C)
    Cv=None
    for pt in (2,3,5,7,11,13,17):
        try:Cv=[[eval_mod(q,pt,P)for q in row]for row in transpose(C)];break
        except ValueError:pass
    if Cv is None:return None
    key=list(range(n));seen=set();solvable=0
    for j in range(lim):
        if j:rr.shuffle(key)
        J=tuple(sorted(basis_mod(Z if j%3!=2 else Cv,key,P)))
        if len(J)<m or J in seen:continue
        seen.add(J)
        T,d=cheapdet([[X[k]for k in J]for X in C])
        if not unit(d):continue
        H0=tuple(k for k in range(n)if k not in J);w=len(H0)
        if not w:return None
        S=mul(T,[[X[k]for k in H0]for X in C]);M=[None]*n
        for x,k in enumerate(J):M[k]=[-z for z in S[x]]
        for x,k in enumerate(H0):M[k]=[K(int(i==x))for i in range(w)]
        A=M+mul(diag,M)
        if any(not any(v and unit(v)for v in R)for R in A):
            # Ties of non-unit coefficients can still produce units; keep the chart.
            pass
        L=[[(val(v),integral_lead(v),i)for i,v in enumerate(R)if v]for R in A]
        if not all(L):continue
        solvable+=1
        for k in range(steps):
            if k==0:E=[0]*w;sign=[1]*w
            elif k<30:E=[0]*w;sign=[rr.choice([-1,1])for _ in range(w)]
            else:
                E=[rr.randrange(-5,6)for _ in range(w)]
                sign=[rr.choice([-1,1])for _ in range(w)]
            good=True
            for R in L:
                lo=min(x+E[i]for x,y,i in R)
                z=sum(y*sign[i]for x,y,i in R if x+E[i]==lo)
                if z not in (1,-1):good=False;break
            if not good:continue
            u=[q*t**e for e,q in zip(E,sign)];L0=[A0[0]for A0 in mul(A,[[z]for z in u])]
            assert all(unit(z) for z in L0)
            x,y=L0[:n],L0[n:]
            assert not any(v[0]for v in mul(C,[[z]for z in x]))
            assert [v[0]for v in mul(diag,[[z]for z in x])]==y
            return dict(pivots=J,free=H0,unit_det=str(d),free_exponents=E,free_signs=sign,base_dual=[str(i)for i in x],correction_inner=[str(i)for i in y],base_units=[(val(i),str(integral_lead(i)))for i in x],correction_units=[(val(i),str(integral_lead(i)))for i in y])
    return None

def run(label,nchild,bases,trials):
    D,W,T=src(label);rr=random.Random(30175);records=[];tt=time.monotonic()
    for order in [(0,1,2),(1,2,0),(2,0,1)]:
        a,b,c=[D[i]for i in order]
        if a!=b:continue
        A=[[X[order[0]].get(i,K.zero)for X in W]for i in range(a)]
        B=[[X[order[1]].get(i,K.zero)for X in W]for i in range(b)]
        n=len(A);r=len(W);done=False;count=0;bh=0
        for I,I0,U,V,detA,detB in seeds(A,B,rr,bases,trials):
            bh+=1
            L=list(combinations(range(len(I0)),nchild))
            rr.shuffle(L)
            for J in L:
                C=[[V[i][j]*U[i][k]for i in range(n)]for j,k in product(J,J)if j!=k]
                if not all(any(R)for R in C):continue # full Jacobian version only
                R=[[V[i][j]*U[i][j]for i in range(n)]for j in J]
                count+=1
                ans=solve(C,R,rr)
                if ans:
                    out=dict(label=label,orientation=order,source_rank=r,flattening_shape=a,paid_rank=n-nchild,recovered_rank=r-n-nchild,common_basis=I,updated_gates=tuple(I0[j]for j in J),detA=str(detA),detB=str(detB),base_count=bh,pairs_tested=count,**ans)
                    (H/f'simultaneous-{label}-{nchild}-{"".join(map(str,order))}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
                    print('VERIFIED UNIT CHART',out,flush=True);done=True;break
            if done:break
            if bh%5==0:print(label,order,'bases',bh,'tuples',count,'elapsed',round(time.monotonic()-tt,3),flush=True)
        records.append(dict(label=label,orientation=order,selected=nchild,bases=bh,templates=count,found=done))
        print(records[-1],flush=True)
        (H/f'simultaneous-{label}-{nchild}-audit.json').write_text(json.dumps(records,separators=(',',':'))+'\n')

if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
