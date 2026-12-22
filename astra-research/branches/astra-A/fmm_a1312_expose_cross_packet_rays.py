"""Cross-packet bridge construction by exact quotient pencil and off-diagonal completion."""
from pathlib import Path
from fractions import Fraction as Q
import collections as co,itertools as it,math,json
import sympy as sp
import fmm_a1237_portal_native_shears as m
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1296_global_ray_circuit_rankone_transfer import intersect
from fmm_a1269_cross_bank_contact_exact_pilot import invert,mix
from fmm_a1302_native_germ_packet_direct_sum_pilot import blocks,pick
from fmm_a1239_portal_laurent_pole_packets import lseries
def rational(q):return Q(q)
def vectorcomb(A,V):
    R={}
    for F,c in zip(A,V):
        if c:m.add(R,F,Q(c))
    return R
def basis(A,d):
    assert A
    B=[];P={}
    for U in A:
        V=U.copy()
        for k,W in P.items():
            if k in V:m.add(V,W,-V[k])
        if V:
            k=min(V);x=V[k];P[k]={j:v/x for j,v in V.items()};B.append(U)
    assert len(B)==d
    return B,invert([[U.get(k,0)for U in B]for k in P]),list(P)
def tocoord(inv,J,V):
    return [sum(c*V.get(j,0)for c,j in zip(row,J))for row in inv]
def full(S,I,h):
    return [[F.copy()for F in S[i]]for i in I]
def finish(S,I,h,u):
    a,b=(h+1)%3,(h+2)%3
    if len(I)==1:return full(S,I,h),'rank1'
    if len(I)==2:
        if all(m.ray(S[i][h])==m.ray(u)for i in I):return full(S,I,h),'already'
        # Determine fixed original common bank and expose a in the opposite varying factor frame.
        for g in (a,b):
            if m.ray(S[I[0]][g])==m.ray(S[I[1]][g]):
                D,inv,J=basis([S[i][h]for i in I],2);z=tocoord(inv,J,u)
                R=full(S,I,h);mix(R,g,h,[0,1],z,0);return R,'rank2 rebase'
        return None,'rank2 alternate structure'
    A0,IA,PA=basis([u,*[S[i][h]for i in I]],3)
    B0,IB,PB=basis([S[i][a]for i in I],3);C0,IC,PC=basis([S[i][b]for i in I],3)
    T=[sp.zeros(3)for _ in range(3)]
    for i in I:
        A,B,C=[tocoord(Inv,J,S[i][r])for r,Inv,J in ((h,IA,PA),(a,IB,PB),(b,IC,PC))]
        for k in range(3):T[k]+=sp.Rational(A[k])*sp.Matrix(B)*sp.Matrix(C).T
    X,Y=T[1],T[2]
    r=next((k for k in range(4)if (X+k*Y).det()),None)
    if r is None:return None,'singular quotient pencil'
    M=X+r*Y;N=Y*M.inv();E=N.eigenvects()
    if any(v.is_Rational is not True for v,n,L in E):return None,'nonsplit quotient'
    Uv=[];lam=[]
    for s,k,L in E:
        Uv.extend(L);lam.extend([s]*len(L))
    if len(Uv)!=3:return None,'nondiagonalizable quotient'
    U=sp.Matrix.hstack(*Uv);V=U.inv()*M;Z=U.inv()*T[0]*V.inv()
    C=rankone_offdiag(Z)
    simple=len(E)==3
    if C is None:return None,'no diagonal completion'if simple else'repeated-spectrum completion missed'
    x0,y0=C
    d=[Z[j,j]-x0[j]*y0[j]for j in range(3)]
    R=[]
    for i in range(3):
        F=[{}, {}, {}]
        F[h]=vectorcomb(A0,[d[i],1-r*lam[i],lam[i]])
        F[a]=vectorcomb(B0,U[:,i]);F[b]=vectorcomb(C0,V[i,:]);R.append(F)
    F=[{}, {}, {}];F[h]=dict(u);F[a]=vectorcomb(B0,x0);F[b]=vectorcomb(C0,y0)
    if not all(F):return None,'would lower packet rank (unexpected)'
    R.append(F)
    return R,'rank4 quotient lift'
def rankone_offdiag(M):
    for A,B in it.product(range(1,8),repeat=2):
        N=[(i,j,M[i,j])for i,j in it.product(range(3),repeat=2)if i!=j]
        if any(bool(T)!=bool((A>>i&1)and(B>>j&1))for i,j,T in N):continue
        X={};Y={};ok=True
        for i,j,z in N:
            if not z:continue
            if i not in X and j not in Y:X[i]=sp.Rational(1)
            change=True
            while change:
                change=False
                for u,v,w in N:
                    if not w:continue
                    if u in X and v not in Y:Y[v]=w/X[u];change=True
                    if v in Y and u not in X:X[u]=w/Y[v];change=True
                    if u in X and v in Y and X[u]*Y[v]!=w:ok=False;break
                if not ok:break
            if not ok:break
        if ok:return [X.get(i,int(A>>i&1)) for i in range(3)],[Y.get(i,int(B>>i&1)) for i in range(3)]
    return None
def checkpacket(S,I,R):
    def tensor(U):
        T=co.defaultdict(Q)
        for W in U:
            for i,j,k in it.product(*W):T[i,j,k]+=W[0][i]*W[1][j]*W[2][k]
        return {k:v for k,v in T.items()if v}
    assert tensor(R)==tensor([S[i]for i in I])
def hunt(S,P,tag):
    C=co.Counter();out=[];unique=set()
    for h in range(3):
        W=[pick([S[i][h]for i in I])for I in P]
        for x,y in it.combinations(range(len(P)),2):
            I,J=P[x],P[y]
            if len(I)==len(J)==1:continue
            L=intersect(W[x],W[y]);C['line_intersections']+=bool(L)
            for u in L:
                key=(h,I,J,m.ray(u))
                if key in unique:continue
                unique.add(key)
                A,a=finish(S,I,h,u);B,b=finish(S,J,h,u)
                C[str((a,b))]+=1
                if A is None or B is None:continue
                checkpacket(S,I,A);checkpacket(S,J,B)
                Q0=A+B
                u0=[i for i,F in enumerate(Q0)if m.ray(F[h])==m.ray(u)]
                assert len(u0)>=2
                P0=[F for i,F in enumerate(S)if i not in set(I+J)]+Q0
                m.brent(P0)
                data=dict(tag=tag,h=h,I=I,J=J,ray=[[i,str(c)]for i,c in u.items()],type=[a,b])
                out.append(data)
                if a!='already' and b!='already' or 'rank4 quotient lift'in(a,b):
                    m.dump_tape(f'A1236/exposed-cross-packet-{tag}-{h}-{len(out)}.json',P0,data.copy())
            if len(L)>1:C['ambiguous_multiline_intersections']+=1
    print(tag,dict(C),'verified crossings',len(out),flush=True)
    return dict(tag=tag,counts=dict(C),crossings=out)
def main():
    H=json.loads(Path('FMM-A1304-all-finite-native-faces-packet-certificates.json').read_text())
    out=[]
    for i,Z in enumerate(z for z in H if z['mode']=='ord'):
        P=list(map(tuple,Z['partition']))
        for q in (0,1,2):
            u=[Q(1)if j in Z['disabled'] or not q else Q(2+(j%3),2+q)for j in range(12)]
            u[6]=Q(q,3)
            S=m.evaluation(u)
            out.append(hunt(S,P,f'{i}-{q}'))
    with Path('FMM-A1312-expose-cross-packet-rays-result.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
