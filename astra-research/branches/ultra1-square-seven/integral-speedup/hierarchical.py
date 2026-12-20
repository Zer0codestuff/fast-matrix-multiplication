#!/usr/bin/env python3
"""Unit rank drops with a second layer of spare gates treated as variables."""
from simultaneous import H,K,t,src,val,unit,integral_lead,nz,eye,invert,transpose,basis_mod,jet,eval_mod,mul,seeds,solve,P
from itertools import product,combinations
import random,json,time,sys

def signs(f):
    return int(integral_lead(f)) if f else 0
def read(s):
    import sympy as sp
    return K.from_expr(sp.sympify(s,locals={'t':sp.Symbol('t')}))
def dot(A,B):return sum((a*b for a,b in zip(A,B)if a and b),K.zero)
def charts(C,U,V,J,E,rr,q0):
    m=len(C);n=len(C[0]);f=list(range(m))
    diag=[[V[i][j]*U[i][j]for i in range(n)]for j in J]
    terms=[(g,h)for g,h in product(J,J)if g!=h]
    M=None
    for pt in (2,3,5,7,11,13,17):
        try:M=[[eval_mod(z,pt,P)for z in R]for R in C];break
        except ValueError:pass
    if M is None:return None
    seen=set()
    for trial in range(10):
        if trial:rr.shuffle(f)
        R=tuple(sorted(basis_mod(M,f,P)))
        if R in seen or len(R)!=q0:continue
        seen.add(R);F=[j for j in range(m)if j not in R]
        C0=[C[j]for j in R]
        a=solve(C0,diag,rr,lim=15,steps=250)
        if a is None:continue
        l=[read(x)for x in a['base_dual']];p=a['pivots']
        V0,d=invert([[C[z][i]for i in p]for z in R]);assert unit(d)
        G=mul([[C[z][i]for i in p]for z in F],V0)
        if any(u!=v for z,U0 in zip(F,mul(G,C0))for u,v in zip(C[z],U0)):continue
        A={(g,e):dot([V[i][g]*l[i]for i in range(n)],[U[i][e]for i in range(n)])for g in J for e in E}
        B={(e,h):dot([V[i][e]*l[i]for i in range(n)],[U[i][h]for i in range(n)])for e in E for h in J}
        D=[[-A[g,e]*B[e,h]for e in E]for g,h in terms]
        D0=mul(G,[D[z]for z in R])
        X=[[u-v for u,v in zip(D[z],T)]for z,T in zip(F,D0)]
        if not X:continue
        b=solve(X,[],rr,lim=14,steps=400)
        if b is None:continue
        x=[read(y)for y in b['base_dual']]
        assert all(unit(y)for y in l+x)
        assert not any(dot(L,l)for L in C)
        assert not any(dot(L,x)for L in X)
        return a,b,R,F,G
    return None

def main(label,k,budget):
    D,W,T=src(label);n=D[0];rr=random.Random(30175);tt=time.monotonic();R0=[]
    orders=[(0,1,2),(1,2,0),(2,0,1)] if len(sys.argv)<5 else [tuple(map(int,sys.argv[4]))]
    for order in orders:
        A=[[X[order[0]].get(i,K.zero)for X in W]for i in range(n)]
        B=[[X[order[1]].get(i,K.zero)for X in W]for i in range(n)]
        h={};slow=0;found=False;bc=0
        for I,I0,U,V,detA,detB in seeds(A,B,rr,budget,25*budget):
            bc+=1
            sample=None
            for pt in (2,3,5,7,11,13,17):
                try:
                    X=[[eval_mod(u,pt,P)for u in row]for row in U]
                    Y=[[eval_mod(u,pt,P)for u in row]for row in V]
                    sample=pt;break
                except ValueError:pass
            if sample is None:continue
            L=list(combinations(range(len(I0)),k));rr.shuffle(L)
            for J in L[:int(sys.argv[5]) if len(sys.argv)>5 else 10**9]:
                Z=[[Y[i][g]*X[i][h]%P for i in range(n)]for g,h in product(J,J)if g!=h]
                rank=len(basis_mod(Z,list(range(len(Z))),P))
                hist=h.get(rank,0);h[rank]=hist+1
                E=tuple(i for i in range(len(I0))if i not in J)
                if not 0<rank<n or len(Z)-rank>=len(E):continue
                slow+=1
                if slow%30==0:print(label,order,'bases',bc,'exact charts',slow,'histogram',h,flush=True)
                G=[[V[i][g]*U[i][h]for i in range(n)]for g,h in product(J,J)if g!=h]
                C=charts(G,U,V,J,E,rr,rank)
                if not C:continue
                a,b,I1,I2,L0=C
                result=dict(label=label,orientation=order,source_rank=len(W),flattening_shape=n,paid_rank=n-k,recovered_rank=len(W)-n-k,common_basis=I,updated_gates=tuple(I0[j]for j in J),activate_gates=tuple(I0[i]for i in E),detA=str(detA),detB=str(detB),base_count=bc,pairs_tested=slow,upper_rows=I1,lower_rows=I2,upper=a,lower=b,dependence=[[str(x)for x in u]for u in L0])
                (H/f'hierarchical-{label}-{k}-{"".join(map(str,order))}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
                print('VERIFIED HIERARCHICAL UNIT CHART',result,flush=True);found=True;break
            if found:break
            if bc%8==0:print(label,order,'bases',bc,'histogram',h,'elapsed',round(time.monotonic()-tt,3),flush=True)
        R0.append(dict(orientation=order,bases=bc,screen_histogram=h,exact_charts=slow,found=found))
        (H/f'hierarchical-{label}-{k}-audit.json').write_text(json.dumps(R0,separators=(',',':'))+'\n')
        print(R0[-1],flush=True)

if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
