#!/usr/bin/env python3
from pair_dependencies import *
def symbolic_packet(q,g,state,permute=False):
    h=q+g;n=q+h
    U=next(z for z in load() if z['file']=='derived/section2/2x2x2-r7-derived-e90d233.json')
    z=parse(U);ww=[(q,h)]*3
    shapes=((h,q,q),(h,h,q),(h,h,h),(q,h,h),(q,q,h),(q,q,q),(h,h,h))
    f=[coef(n,tuple(g[j]for g in z),ww,s0)for j,s0 in enumerate(shapes)]
    F=[];tag=[]
    chart={}
    for ii,jj,o0 in [(0,4,(h,q,q)),(3,1,(q,h,h)),(2,6,(h,h,h))]:
        I,J,K=assignment(shapes[ii],(shapes[jj][2],shapes[jj][0],shapes[jj][1]),o0)
        if ii==2 and permute:
            Q=I[:]
            for i in range(min(q,g)):
                a,b=I[i];c,d=I[q+i]
                Q[i]=(a,d);Q[q+i]=(c,b)
            I=Q
        X,Y,Z=[range(len(v))for v in (I,J,K)]
        A={(i,j):f[ii][0].get((a,b),{})for i,(a,_)in enumerate(I)for j,(b,_)in enumerate(J)}
        B={(j,k):f[ii][1].get((b,c),{})for j,(b,_)in enumerate(J)for k,(c,_)in enumerate(K)}
        C={(i,k):f[ii][2].get((a,c),{})for i,(a,_)in enumerate(I)for k,(c,_)in enumerate(K)}
        U={(j,k):f[jj][0].get((b,c),{})for j,(_,b)in enumerate(J)for k,(_,c)in enumerate(K)}
        V={(k,i):f[jj][1].get((c,a),{})for k,(_,c)in enumerate(K)for i,(_,a)in enumerate(I)}
        W={(j,i):f[jj][2].get((b,a),{})for j,(_,b)in enumerate(J)for i,(_,a)in enumerate(I)}
        for i,j,k in set(permutations(state)):
            if (i,j)not in A or (j,k)not in B or (i,k)not in C:continue
            R=(add(A[i,j],U[j,k]),add(B[j,k],V[k,i]),add(C[i,k],W[j,i]))
            if all(R):F.append(R);tag.append((ii,i,j,k))
    return F,tag
def flat(F,j):
    rows=defaultdict(dict)
    for t in F:
        for i,c in t[(j+1)%3].items():
            for k,d in t[(j+2)%3].items():
                D=rows[i,k]
                for a,b in t[j].items():D[a]=D.get(a,0)+b*c*d
    dis=sorted({a for r in rows.values()for a in r})
    S={a:i for i,a in enumerate(dis)}
    V=({S[a]:b for a,b in R.items() if b}for R in rows.values())
    return len(S)-len(list(kernelQ(V,len(S))))
if __name__=='__main__':
    for s in [(0,1,2),(0,1,1),(0,0,0),(0,0,4),(0,1,4),(0,4,5),(4,5,6),(4,4,4),(4,4,5),(0,4,4)]:
        T,t=symbolic_packet(4,3,s)
        V=merge(T)
        print(s,len(T),len(V),tuple(flat(V,j)for j in range(3)),tuple(trim(V,j)[0]['relations']for j in range(3)))
