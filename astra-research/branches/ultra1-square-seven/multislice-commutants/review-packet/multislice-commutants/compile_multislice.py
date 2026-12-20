#!/usr/bin/env python3
"""Materialize full-width simultaneous free refunds with exact polynomial gates."""
from itertools import product,combinations
from pathlib import Path
import json
import sys
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'block-selectors'))
from build import eye,mul,cols,inv,add,chart,paid_matrix
from zero_refund import ray_chart

def scale(c,A):return [[c*x for x in u] for u in A]
def zero(s):return [[0]*s for _ in range(s)]

def p_multiply(A,B):
    return [mul(A[0],B[0]),add(mul(A[0],B[1]),mul(A[1],B[0]))]

def p_inverse(A):
    U=inv(A[0])
    return [U,scale(-1,mul(mul(U,A[1]),U))]

def frame(A,B,w,D,I,J,targets,meta):
    r=len(A);s=len(D[0][0]); N=2*s
    assert len(B)==len(w)==len(D)==r and len(I)==len(J)==2 and not set(I)&set(J)
    H0=sorted(set(range(r))-set(I)-set(J));h=len(H0)
    Ai=inv(cols([A[i] for i in I]));Bi=inv(cols([B[j] for j in J]))
    alpha=mul(Ai,cols([A[k] for k in H0]))
    beta=mul(Bi,cols([B[k] for k in H0]))
    Id=eye(s)
    Dinv=[p_inverse(u) for u in D]
    for e in range(2):
        for a,b,i,j in product(range(2),range(2),range(s),range(s)):
            assert sum(A[k][a]*B[k][b]*D[k][e][i][j] for k in range(r))==0
    for O in targets:
        for U in D:
            for V in U: assert mul(O,V)==mul(V,O)
    L={};R={}
    for l,k in enumerate(H0):
        L[l,k]=Dinv[k];R[l,k]=[Id,zero(s)]
        for t,j in enumerate(J):L[l,j]=[scale(-beta[t][l],U) for U in Dinv[j]]
        for t,i in enumerate(I):R[l,i]=[scale(-alpha[t][l],U) for U in p_multiply(Dinv[i],D[k])]
    P=[[mul(U,O) for U in D[k]] for k,O in ((k,O) for k in range(r) for O in targets)]
    G=[]
    for k,i,j in product(range(r),range(s),range(s)):
        x=[[a*s+i,0,t] for a,t in enumerate(A[k]) if t]
        y=[[b*s+j,0,t] for b,t in enumerate(B[k]) if t]
        for l,v in product(range(h),range(s)):
            if (l,k) in L:x += [[N+l*s+v,z+1,L[l,k][z][v][i]] for z in range(2) if L[l,k][z][v][i]]
            if (l,k) in R:y += [[N+l*s+v,z+1,R[l,k][z][j][v]] for z in range(2) if R[l,k][z][j][v]]
        o=[[i*s+j,0,w[k]]]
        for e,z in product(range(len(targets)),range(2)):
            d=P[k*len(targets)+e][z][i][j]
            if d:o.append([s*s+e,z-2,d])
        G.append([x,y,o])
    return dict(s=s,free_block_count=h,dims=[2*s+h*s,2*s+h*s,s*s+len(targets)],
                native_shape=[s,2,s],old_gates=r,scalar_terms=len(G),gates=G,metadata=meta,
                old_left=A,old_right=B,old_output=w,block_weights=D)

def kb(A,B):
    return [[a*b for a in u for b in v] for u in A for v in B]

def tensor_matrix(A,B):
    return [[A[i][j]*B[u][v] for j,v in product(range(len(A[0])),range(len(B[0])))]
            for i,u in product(range(len(A)),range(len(B)))]

def unit(p,i,j):
    return [[int(a==i and b==j) for b in range(p)] for a in range(p)]

def clock(M,d,p,whole):
    T=paid_matrix(M,d);assert T['perfect']
    I=eye(p*d)
    Y=tensor_matrix(eye(p),T['Y'])
    Z=add(I,Y,2,M)
    A,B,w=ray_chart(M)
    D=[[U,zero(p*d)] for U in (scale(-1,Z),scale(-1,Z),scale(-1,I),scale(-1,Y),I,Y)]
    b=eye(d);W=[b]
    if whole:
        for j in range(1,d):W.append(mul(W[-1],T['Y']))
    S=[tensor_matrix(unit(p,i,j),V) for i,j in product(range(p),repeat=2) for V in W]
    meta=dict(kind='clock-centralizer' if whole else 'clock-ordinary',M=M,d=d,p=p,polynomial=T['polynomial'])
    return frame(A,B,w,D,[2,3],[0,1],S,meta)

def rank_one(a,b):return [[x*y for y in b] for x in a]

def clock_menu(M,d,shapes):
    S0=sum(p*n for p,n in shapes)
    assert S0%2==0 and all(n%(2*d)==0 for p,n in shapes)
    s=S0//2
    T=paid_matrix(M,d);assert T['perfect']
    I=eye(s);Y=tensor_matrix(eye(s//d),T['Y']);Z=add(I,Y,2,M)
    A,B,w=ray_chart(M)
    D=[[U,zero(s)] for U in (scale(-1,Z),scale(-1,Z),scale(-1,I),scale(-1,Y),I,Y)]
    out=[];o=0
    for p,n in shapes:
        b=n//2
        for i,j in product(range(p),repeat=2):
            W=zero(s)
            for k in range(b):W[o+i*b+k][o+j*b+k]=1
            out.append(W)
        o+=p*b
    assert o==s
    return frame(A,B,w,D,[2,3],[0,1],out,dict(kind='clock-menu',M=M,d=d,shapes=shapes,polynomial=T['polynomial']))

def universality_chart():
    A=[[1,0],[0,1],[5,11],[-3,-8],[-4,-7],[1,3]]
    return A,A,[2,2,1,-1,-1,-1]

def basis(i,j,k):return [int(x==i and y==j) for x,y in k]

def algebra(kind):
    if kind=='dual':
        ids=[(0,0),(0,1)]
        T=[[[int((i+j==k) and i+j<2) for k in range(2)] for j in range(2)] for i in range(2)]
        return T,[1,0]
    ids=[(0,0),(0,1),(1,1)] if kind=='upper-triangular' else list(product(range(2),repeat=2))
    T=[[[int(b==c and a==e and d==f) for e,f in ids] for c,d in ids] for a,b in ids]
    return T,[0,1] if kind=='upper-triangular' else [1,2]

def universal(kind):
    A,B,c=universality_chart();T,generators=algebra(kind);s=len(T)
    k1=[12,-77,-4,8,1,0]
    k2=[-105,616,24,-55,0,0]
    updates=list(zip(k1,k2))
    P,Q=([list(x) for x in zip(*T[g])] for g in generators)
    signs=[1,1,1,-1,-1,-1]
    D=[[scale(e,eye(s)),add(P,Q,x,y)] for e,(x,y) in zip(signs,updates)]
    S=[[[T[j][i][k] for j in range(s)] for k in range(s)] for i in range(s)]
    return frame(A,B,c,D,[3,5],[0,1],S,dict(kind='commutant-algebra',name=kind,table=T,generators=[P,Q],kernel_directions=[k1,k2]))

def main():
    F=(
      ('clock17-s8-ordinary',clock(17,4,2,False)),
      ('clock17-s8-all',clock(17,4,2,True)),
      ('clock17-s12-all',clock(17,4,3,True)),
      ('clock27-s18-ordinary',clock(27,9,2,False)),
      ('clock17-s16-unequal-menu',clock_menu(17,4,[(1,16),(2,8)])),
      ('universal-dual',universal('dual')),
      ('universal-triangular',universal('upper-triangular')),
      ('universal-M2',universal('M2')),
    )
    for name,Z in F:
        (H/(name+'.json')).write_text(json.dumps(Z,separators=(',',':'))+'\n')
        print(dict(file=name,dimensions=Z['dims'],source_microproducts=Z['scalar_terms']),flush=True)
if __name__=='__main__':main()
