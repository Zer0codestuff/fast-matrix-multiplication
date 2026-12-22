"""Verification-only independent Gaussian unit certificates of every finite 60-chart packet."""
from pathlib import Path
import collections as co,itertools as it,json
from fmm_a1264_independent_portal_unit_minor_verifier import input_banks,mm,aa,invert
from fmm_a1302_native_germ_packet_direct_sum_pilot import blocks
import fmm_a1237_portal_native_shears as m
def clear_vars(F,D):
    A=[]
    d={k-(k>6)for k in D}
    assert 6 not in D
    for U in F:
        T=[]
        for V in U:
            R={}
            for k,L in V.items():
                P={}
                for e,v in L.items():aa(P,{tuple(0 if i in d else u for i,u in enumerate(e)):v})
                if P:R[k]=P
            T.append(R)
        A.append(T)
    return A
def eliminate(M,I,mode):
    for i,j,z in I:
        V=M.pop(i);x=V.pop(j);ix=invert(x,mode)
        for k,C in M.items():
            if j in C:
                c=mm(C.pop(j),ix)
                for l,P in V.items():
                    W=C.setdefault(l,{})
                    aa(W,mm(c,P),-1)
                    if not W:C.pop(l,None)
    return len(I)
def transpose(D):
    M=co.defaultdict(dict)
    for j,V in D.items():
        for i,L in V.items():
            if L:M[i][j]=L.copy()
    return dict(M)
def koszul(F,I,qrows,h):
    a,b=(h+1)%3,(h+2)%3
    T=co.defaultdict(dict)
    for i in I:
        D=F[i]
        for x,y,z in it.product(range(3),repeat=3):
            X=D[h].get(qrows[h][x],{});Y=D[a].get(qrows[a][y],{});Z=D[b].get(qrows[b][z],{})
            if X and Y and Z:aa(T[x,y,z],mm(mm(X,Y),Z))
    O={j:{}for j in range(9)};J={s:i for i,s in enumerate(it.combinations(range(3),2))}
    for (x,y,z),V in T.items():
        for u in range(3):
            if x!=u:aa(O[3*u+y].setdefault(3*J[tuple(sorted((x,u)))]+z,{}),V,1 if x<u else -1)
    return O
def main():
    H=json.loads(Path('FMM-A1304-all-finite-native-faces-packet-certificates.json').read_text())
    A=m.evaluation(m.A['base']);L,_=m.labels(A);Ls,_=m.labels(A,1000033);assert L==Ls
    D=co.defaultdict(list)
    for W in m.G['maximal_faces']:D[tuple(blocks(L,{0,21}|(set(W)&set(range(48)))))].append(W)
    pts=co.Counter()
    for Z in H:
        mode=Z['mode'];P=list(map(tuple,Z['partition']));d=Z['disabled']
        faces=D[tuple(P)]
        assert len(faces)==Z['face_count']
        assert all(m.AX[j]not in W for W in faces for j in d)
        F=clear_vars(input_banks({'zero':0,'one':1,'ord':None}[mode]),d)
        lookup={}
        for I,M in Z['packets']:
            I=tuple(I);lookup[I]=M
            assert I in P and len(I)>1
            r=0
            for h,B in enumerate(M['certs']):
                Q=transpose({i:F[i][h]for i in I})
                V=B['pivots']
                assert M['cols'][h]==[j for i,j,z in V] and M['rows'][h]==[i for i,j,z in V]
                r=max(r,eliminate(Q,V,mode))
                assert not any(Q.values())
                pts['packet_spans']+=1
            for h,B in M.get('Koszul',[]):
                K=transpose(koszul(F,I,M['rows'],h))
                k=eliminate(K,B['pivots'],mode)
                if k>=7:
                    pts['Koszul_minors']+=1
                    r=max(r,4)
            assert r==len(I)
        assert set(lookup)=={I for I in P if len(I)>1}
        for h,R in enumerate(Z['grids']):
            a,b=(h+1)%3,(h+2)%3
            J=[(I[0],I[0])if len(I)==1 else None for I in P]
            Q=[]
            for I in P:
                if len(I)==1:Q.append([I[0],I[0]])
                else:Q.extend(list(x)for x in it.product(lookup[I]['cols'][a],lookup[I]['cols'][b]))
            assert Q==R['grids']
            M=transpose({j:{36*k+l:mm(A,B)for k,A in F[x][a].items()for l,B in F[y][b].items()}for j,(x,y)in enumerate(Q)})
            assert eliminate(M,R['certificate']['pivots'],mode)==len(Q)
            pts['grid_minors']+=1
        print(mode,len(faces),dict(pts),flush=True)
    assert len(H)==3*len(D)
if __name__=='__main__':main()
