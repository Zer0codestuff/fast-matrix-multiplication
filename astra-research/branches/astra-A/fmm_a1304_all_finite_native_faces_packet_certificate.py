"""Whole shear-packet envelopes and tensor-rank certificates across the finite chart."""
from pathlib import Path
from fractions import Fraction as Q
import itertools as it,collections as co,json
import fmm_a1237_portal_native_shears as m
import fmm_a1263_exact_tuple_portal_pivots as p
from fmm_a1302_native_germ_packet_direct_sum_pilot import blocks
B=p.prep
def solve(A,mode,h=0):
    p.prep=lambda *ignore:A
    out=p.run(mode,h,'pair')
    p.prep=B
    return out
def koszul(F,I,qrows,h):
    a,b=(h+1)%3,(h+2)%3
    T=co.defaultdict(dict)
    for i in I:
        D=F[i]
        for x,y,z in it.product(range(3),repeat=3):
            X=D[h].get(qrows[h][x],{});Y=D[a].get(qrows[a][y],{});Z=D[b].get(qrows[b][z],{})
            if X and Y and Z:p.add(T[x,y,z],p.mul(p.mul(X,Y),Z))
    O={j:{}for j in range(9)};J={s:i for i,s in enumerate(it.combinations(range(3),2))}
    for (x,y,z),V in T.items():
        for u in range(3):
            if x!=u:p.add(O[3*u+y].setdefault(3*J[tuple(sorted((x,u)))]+z,{}),V,1 if x<u else -1)
    return {i:{k:W for k,W in V.items()if W}for i,V in O.items()}
def restrict(F,disabled):
    U=[]
    for T in F:
        W=[]
        for D in T:
            V={}
            for k,L in D.items():
                R=co.defaultdict(Q)
                for e,v in L.items():R[tuple(0 if i in disabled else u for i,u in enumerate(e))]+=v
                R={e:v for e,v in R.items() if v}
                if R:V[k]=R
            W.append(V)
        U.append(W)
    return U
def main():
    S=m.evaluation(m.A['base']);L,_=m.labels(S)
    partitions=co.defaultdict(list)
    for W in m.G['maximal_faces']:partitions[tuple(blocks(L,{0,21}|(set(W)&set(range(48)))))].append(W)
    H=[]
    for mode,c in [('zero',0),('one',1),('ord',None)]:
      for f,(P,faces) in enumerate(partitions.items()):
        disabled=[i for i,j in enumerate(m.AX) if not any(j in W for W in faces)]
        F=restrict(p.local(c),disabled);J={}
        for I in P:
            if len(I)==1:continue
            cols=[];rows=[];ds=[]
            for h in range(3):
                R=solve({i:F[i][h]for i in I},mode,h)
                cols.append([j for i,j,z in R['pivots']]);rows.append([i for i,j,z in R['pivots']]);ds.append(R)
            J[I]=dict(cols=cols,rows=rows,certs=ds,generated=not any(z['residual']for z in ds))
            if len(I)==4 and all(len(U)==3 for U in cols):
                K=[]
                for h in range(3):
                    R=solve(koszul(F,I,rows,h),mode,h);K.append([h,R])
                    if len(R['pivots'])>=7:break
                J[I]['Koszul']=K
            r=max(map(len,cols))
            if len(I)==4 and any(len(z['pivots'])>=7 for h,z in J[I].get('Koszul',[])):r=4
            J[I]['rank_lower']=r
            print('packet summary',mode,f,I,list(map(len,cols)),'generated',J[I]['generated'],'tensor lower',r,flush=True)
        proof=[]
        for h in range(3):
            a,b=(h+1)%3,(h+2)%3
            G=[]
            for I in P:
                if len(I)==1:G.append((I[0],I[0]))
                else:G.extend(it.product(J[I]['cols'][a],J[I]['cols'][b]))
            X={k:{36*i+j:p.mul(A,B)for i,A in F[x][a].items()for j,B in F[y][b].items()}for k,(x,y)in enumerate(G)}
            R=solve(X,mode,h);proof.append(dict(grids=G,certificate=R))
            print('grid summary',mode,f,h,len(G),len(R['pivots']),flush=True)
        H.append(dict(mode=mode,partition=P,face_count=len(faces),disabled=disabled,packets=[[I,V]for I,V in J.items()],grids=proof))
    with Path('FMM-A1304-all-finite-native-faces-packet-certificates.json').open('x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
if __name__=='__main__':main()
