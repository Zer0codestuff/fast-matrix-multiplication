"""Independent exact-orbit and local identities inside the certified full tangent upper bound."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations
from collections import defaultdict,Counter
import json
import numpy as np
from verify_tensor import read
p=65521

def fq(q):
    q=Q(q);return q.numerator*pow(q.denominator,-1,p)%p
def main():
    sh,T,_,_,sha=read(Path('FMM-D13-313-35-dirty-scheme.json'))
    dims=[sh[k]*sh[(k+1)%3] for k in range(3)]
    A=[[{i:Q(v) for i,v in f} for f in r[1:]] for r in T]
    w=[r[0] for r in T]
    P=[tuple(next(i for i,v in f.items() if fq(v)) for f in r[:2]) for r in A]
    names=[[{j:c+j+sum(dims[:k])-sum(int(t<k) for t in range(2))-int(k<2 and P[i][k]<j) for j in range(dims[k]) if k==2 or j!=P[i][k]} for k in range(3)] for i,c in enumerate(range(0,len(T)*(sum(dims)-2),sum(dims)-2))]
    assert set(q for s in names for v in s for q in v.values())==set(range(len(T)*(sum(dims)-2)))
    F={}
    O=[];counts=Counter()
    def entry(delta):
        P0={}
        extra=defaultdict(Q)
        for (i,k),v in delta.items():
            w0=v.get(P[i][k],0)/A[i][k][P[i][k]] if k<2 else Q(0)
            if w0:
                extra[i]+=w0
                v={j:v.get(j,0)-t*w0 for j,t in A[i][k].items()}|{j:t for j,t in v.items() if j not in A[i][k]}
            for j,q in v.items():
                z=fq(q if k<2 else q*w[i])
                if z:
                    P0[names[i][k][j]]=z
        for i,k in extra.items():
            for j,v in A[i][2].items():
                pos=names[i][2][j];z=(P0.get(pos,0)+fq(w[i]*k*v))%p
                if z:P0[pos]=z
                else:P0.pop(pos,None)
        return P0
    def accept(q,label,info):
        counts[label]+=1
        z=q.copy()
        while z:
            p0=min(z);c=z[p0]
            V=F.get(p0)
            if V is None:
                q0=pow(c,-1,p);F[p0]={j:s*q0%p for j,s in z.items()}
                O.append(dict(label=label,info=info,modular_generator=sorted(q.items())))
                return True
            for j,a in V.items():
                b=(z.get(j,0)-c*a)%p
                if b:z[j]=b
                else:z.pop(j,None)
        return False
    for k in range(3):
        C=defaultdict(list)
        for i,z in enumerate(A):
            q=next(iter(z[k].values()))
            C[tuple((a,v/q) for a,v in z[k].items())].append(i)
        for group in C.values():
            for i,j in combinations(group,2):
                k0=next(iter(A[i][k]));rk=A[j][k][k0]/A[i][k][k0]
                for a,b in [(i,j),(j,i)]:
                    k0=next(iter(A[a][k]));rk=A[b][k][k0]/A[a][k][k0]
                    l,m=(k+1)%3,(k+2)%3
                    q=entry({(a,l):A[b][l],(b,m):{t:-w[a]*v/(rk*w[b]) for t,v in A[a][m].items()}})
                    accept(q,'flip',[a,b,k])
    print('ordinary flip count',counts['flip'],'independent',len(F),flush=True)
    for k,N in enumerate(sh):
        other=(k-1)%3;v0=sh[(k+1)%3]
        for a,b in product(range(N),repeat=2):
            V={}
            for i,U in enumerate(A):
                y={a*v0+l:q for j,q in U[k].items() for j0,l in [divmod(j,v0)] if j0==b}
                z={l*N+b:-q for j,q in U[other].items() for l,j0 in [divmod(j,N)] if j0==a}
                if y:V[i,k]=y
                if z:V[i,other]=z
            accept(entry(V),'ambient_gauge',[k,a,b])
    print('plus ambient gauge',len(F),flush=True)
    from packet_313_rational_nonflip_families import write_germ,expand
    for i,G in enumerate(write_germ()):
        V={}
        for j,k in G['affected']:
            r=expand(G['G'][j][k]+G['H'][j][k],k)
            t=expand(G['A'][j][k],k)
            z=G['ids'][j]
            x0=next(h for h,a in enumerate(t) if a)
            t0=A[z][k][x0]*(w[z]*G['den'] if k==2 else 1)
            assert all(Q(int(v))*t0==A[z][k].get(h,0)*int(t[x0])*(w[z]*G['den'] if k==2 else 1) for h,v in enumerate(t))
            V[z,k]={h:Q(int(v))*t0/int(t[x0])/(w[z]*G['den'] if k==2 else 1) for h,v in enumerate(r) if v}
        accept(entry(V),'T18_curve',i)
    print('plus T18',len(F),flush=True)
    H=json.load(open('packet_313_sparse_jacobian_dirty_exact_result.json'))['directions'][2]
    q0={names[i][k][a]:fq(v) for i,k,R in H['factors'] for a,v in R}
    accept(q0,'atom11_curve',0)
    print('plus atom11',len(F),flush=True)
    D=dict(sha=sha,prime=p,estimated_nullity_upper=632,offered=dict(counts),accepted=dict(Counter(x['label'] for x in O)),known_independent=len(F),generators=O)
    Path('packet_313_global_tangent_generators_result.json').write_text(json.dumps(D,separators=(',',':'))+'\n')
if __name__=='__main__':main()
