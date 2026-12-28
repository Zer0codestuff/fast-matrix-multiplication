#!/usr/bin/env python3
from core import *
def run(n,L,R,s,seed,mode):
    rng=random.Random(seed); a=(1+pow(10*L*L,-1,P))%P
    edges=[ij for ij in combinations(range(n),2) if ij[0]%L!=ij[1]%L]; rng.shuffle(edges); edges=edges[:R]; mh=mons(n,2); off={m:i for i,m in enumerate(mh)}; pts=[]; W=[]
    for k,(i,j) in enumerate(edges):
        c=1 if k<s else a; row={off[i,j]:1,off[i,i]:c,off[j,j]:c}; W.append(row)
        if k<s: pts.append(tuple(int(x==i or x==j) for x in range(n)))
    if mode=='generic':
        pts=[]; W=[]
        for k in range(s):
            while True:
                z=tuple(rng.randrange(P) for _ in range(n))
                if sum(z)%P: break
            pts.append(z); W.append(sp([ev(z,m) for m in mh]))
        W.extend(sp([rng.randrange(P) for _ in mh]) for _ in range(R-s))
    E=echelon(W); assert len(E)==R; K=kernel(E,len(mh)); D=L+1
    ED,fd,rowsD=macaulay(n,2,D,K); EE,fe,rowsE=macaulay(n,2,D+1,K); assert len(fd)==len(fe)==s,(n,L,R,s,mode,len(fd),len(fe))
    if s:
        md=mons(n,D); me=mons(n,D+1); off={m:i for i,m in enumerate(me)}
        T=[transpose([reduce(EE,fe,{off[mulmon(md[j],(i,))]:1}) for j in fd]) for i in range(n)]; H=inv(lincomb(T,[1]*n)); M=[mm(H,A) for A in T]
        for t in range(P):
            Z=lincomb(M,[pow(t,i,P) for i in range(n)]); f=charpoly(Z); roots=[l for l in range(P) if polval_desc(f,l)==0]
            if len(roots)==s: break
        else: raise AssertionError('separator')
        found=[]
        for l in roots:
            E=echelon(sp([(Z[i][j]-l*int(i==j))%P for j in range(s)]) for i in range(s)); ker=kernel(E,s); assert len(ker)==1; v=[ker[0].get(i,0) for i in range(s)]; j=next(i for i,x in enumerate(v) if x); z=tuple(mv(B,v)[j]*pow(v[j],-1,P)%P for B in M); assert all(mv(B,v)==[c*x%P for x in v] for B,c in zip(M,z)); found.append(z)
        truth=[tuple(x*pow(sum(z),-1,P)%P for x in z) for z in pts]; assert sorted(found)==sorted(truth)
    return dict(n=n,L=L,R=R,s=s,mode=mode,degree=[D,D+1],macaulay_ranks=[len(ED),len(EE)],macaulay_rows=[len(mons(n,D)),len(mons(n,D+1))],macaulay_columns=[rowsD,rowsE],recovered=s)
if __name__=='__main__':
    cases=[]
    for n,L,R in ((4,2,4),(5,3,7),(5,4,9)):
        for s in sorted({0,1,R//2,R}):
            for mode in ('witness','generic'): cases.append(run(n,L,R,s,1000+100*n+s,mode))
    print(json.dumps(dict(prime=P,cases=cases,total_recovered=sum(x['recovered'] for x in cases)),sort_keys=True,indent=2))
