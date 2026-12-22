"""Two-bank crossing beyond a single fixed-ray action, exact low-dimensional span contacts."""
from pathlib import Path
import itertools as it,collections as co,random,json
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies,envelope
from fmm_a1239_portal_laurent_pole_packets import lseries
def groups(S,h):
    D=co.defaultdict(list)
    for i,W in enumerate(S):D[m.ray(W[h])].append(i)
    return list(D.values())
def relations(S,g,h):
    H=groups(S,h);P=[set().union(*(S[i][g]for i in L))for L in H]
    R=[]
    for i,j in it.combinations(range(len(H)),2):
        A,B=H[i],H[j];M=P[i]&P[j]
        if len(A)==len(B)==1 or not M:continue
        L=[S[z][g]for z in A+B]
        pp,kk=dependencies(L,m.P)
        if not kk:continue
        vv,K=dependencies(L)
        for k in K:
            a=[k.get(u,0)for u in range(len(A))]
            b=[-k.get(u+len(A),0)for u in range(len(B))]
            assert any(a)and any(b)
            if sum(bool(x)for x in a)==sum(bool(x)for x in b)==1:continue
            R.append((A,B,a,b))
    return R
def invert(A):
    n=len(A)
    W=[[Q(v)for v in R]+[Q(j==i)for j in range(n)]for i,R in enumerate(A)]
    for i in range(n):
        k=next(j for j in range(i,n)if W[j][i])
        W[i],W[k]=W[k],W[i]
        p=W[i][i];W[i]=[x/p for x in W[i]]
        for j in range(n):
            if j!=i and (c:=W[j][i]):W[j]=[x-c*y for x,y in zip(W[j],W[i])]
    return [z[n:]for z in W]
def mix(S,h,g,B,v,style):
    r=next(k for k,a in enumerate(v)if a);n=len(B)
    if n==1:return
    q=3-h-g
    cols=[[Q(a)for a in v]]
    for i in range(n):
        if i!=r:
            w=[Q(j==i)for j in range(n)]
            w=[x+Q(style*(i+1))*y for x,y in zip(w,v)]
            cols.append(w)
    inv=invert(list(zip(*cols)))
    F=m.ray(S[B[0]][h]);C=[S[i][h][F[0][0]] for i in B]
    X=[S[i][g].copy()for i in B];Y=[S[i][q].copy()for i in B]
    for k,i in enumerate(B):
        S[i][h]=dict(F);S[i][g]={};S[i][q]={}
        for j in range(n):
            m.add(S[i][g],X[j],cols[k][j])
            m.add(S[i][q],Y[j],inv[k][j]*C[j])
def pilot_states():
    yield 'base',m.evaluation(m.A['base'])
    for u in [Q(1,2),Q(-1,2),Q(2)]:
        yield str(u),m.evaluation([2,Q(1,3),-2,1,-1,Q(1,3),u,Q(-1,2),1,-2,2,Q(1,2)])
    T=lseries([(Q(1),0)for _ in range(12)],(1,Q(1),1),emin=-16,emax=9)
    yield 'one',[[E[min(E)]for E in V]for V in T if sum(map(min,V))==0]
def main():
    H=[]
    for key,S in pilot_states():
        A=[]
        for h,g in it.permutations(range(3),2):
            R=relations(S,g,h);C=co.Counter();W0=[]
            for U,V,a,b in R:
                for s in (-1,0,1):
                    T=[[P.copy()for P in B]for B in S]
                    mix(T,h,g,U,a,s);mix(T,h,g,V,b,-s)
                    assert m.ray(T[U[0]][g])==m.ray(T[V[0]][g])
                    K,J,L=envelope(T,g)
                    pp,kk=dependencies(L,m.P)
                    C['samples']+=1
                    if kk:
                        ps,K0=dependencies(L)
                        if K0:
                            C['exact_second_bank_grid_slack']+=1
                            m.brent(T)
                            z=dict(U=U,V=V,a=list(map(str,a)),b=list(map(str,b)),style=s,groups=K,nullity=len(K0),kernels=[[[J[i],str(v)]for i,v in z.items()]for z in K0])
                            W0.append(z)
                            if len(W0)<=3:m.dump_tape(f'A1236/cross-contact-{key.replace("/","_")}-{h}-{g}-{len(W0)}.json',T,z.copy())
            A.append(dict(first=h,second=g,contacts=len(R),counts=C,slack=W0))
            print(key,h,g,'contacts',len(R),dict(C),flush=True)
        H.append(dict(name=key,cases=A))
    with Path('FMM-A1269-cross-bank-contact-pilot-result.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
