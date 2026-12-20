#!/usr/bin/env python3
"""Independent exterior encoders in a triangle-free part of a larger product."""
from pathlib import Path
from itertools import product,combinations,chain
from multiprocessing import cpu_count
from collections import Counter
from fractions import Fraction as Q
import argparse,sys,json,subprocess,gzip,hashlib,random,math,io,heapq
D=Path(__file__).resolve().parent
B=D.parent
for p in ('ultra-two-square','ultra-five-square-lifting','ultra-three-square-composition','ultra-six-ten-row-maps'):
    sys.path.insert(0,str(B/p))
import engine as e
from crop_336 import read as reduced

def import_seed(f):
    if f.suffix=='.json':
        z=json.loads(f.read_text());d=tuple(z['n'])
        try:d,T=e.load(f)
        except (ValueError,TypeError,KeyError):
            if all(j in z for j in ('u','v','w'))and 'u_fresh'not in z:
                T=[(Q(1),*[{i:Q(v)for i,v in enumerate(R)if Q(v)}for R in U])for U in zip(z['u'],z['v'],z['w'])]
            else:T=[(Q(1),*[{i:Q(v)for i,v in enumerate(R)if Q(v)}for R in U])for U in reduced(f,d)]
    else:d,T=e.load(f)
    return tuple(d),T

def extras(d,K):
    return [tuple(i for i in range(d[h])if i not in K[h])for h in range(3)]

def graph(d,mask,fills,K):
    core=[]
    for h in range(3):
        q=(h+1)%3
        core.append({d[q]*i+j for i in K[h] for j in K[q]})
        assert not core[-1]&mask[h]
    G=[set(core[h])|set(fills[h])for h in range(3)]
    def walk(i,k,j):
        return d[1]*i+k in G[0] and d[2]*k+j in G[1] and d[0]*j+i in G[2]
    for i,k,j in product(*(range(v)for v in d)):
        assert walk(i,k,j)==(i in K[0]and k in K[1]and j in K[2])
    return G

def acyclic_ext(d,K,H,mask):
    N=extras(d,K);O=[dict(zip(N[h],H[h]))for h in range(3)]
    G=[tuple(sorted(d[(h+1)%3]*i+j for i,j in product(range(d[h]),range(d[(h+1)%3]))
            if (i not in O[h]or O[h][i]==1) and (j not in O[(h+1)%3]or O[(h+1)%3][j]==0)
            and not(i not in O[h]and j not in O[(h+1)%3])
            and d[(h+1)%3]*i+j not in mask[h]))for h in range(3)]
    return G

def maximal_ext(d,K,F,mask,priority,rng,maxq):
    G=graph(d,mask,F,K)
    W=[]
    for h in range(3):
        q=(h+1)%3
        for i,j in product(range(d[h]),range(d[q])):
            z=d[q]*i+j
            if z not in G[h]and z not in mask[h]:
                W.append((priority[h].get(z,0),rng.random(),h,i,j,z))
    W.sort(reverse=True)
    F=list(map(set,F))
    for _,_,h,i,j,z in W:
        q=(h+1)%3;r=(h+2)%3
        if len(F[h])>=maxq:continue
        if any(d[r]*j+k in G[q] and d[h]*k+i in G[r] for k in range(d[r])):continue
        G[h].add(z);F[h].add(z)
    graph(d,mask,F,K)
    return tuple(tuple(sorted(f))for f in F)

def possible_cores(d,T,n,mask,cap,sample,rng,provided=None):
    if provided is not None:
        for h in range(3):assert len(provided[h])==n
        return [(sum(all(any(j in S for j in U)for U,S in zip(F,({d[(h+1)%3]*i+j for i in provided[h]for j in provided[(h+1)%3]}for h in range(3))))for w,*F in T),provided)]
    C=[list(combinations(range(m),n))for m in d]
    # Source coordinate support as bitsets, avoiding re-expansion of products.
    M=[]
    for h in range(3):
        q=(h+1)%3;A=[0]*(d[h]*d[q])
        for i,(_, *F)in enumerate(T):
            z=1<<i
            for j in F[h]:A[j]|=z
        P={}
        for I,J in product(C[h],C[q]):
            H=tuple(d[q]*i+j for i in I for j in J)
            if any(j in mask[h]for j in H):continue
            u=0
            for j in H:u|=A[j]
            P[I,J]=u
        M.append(P)
    S=math.prod(map(len,C));H=[]
    if S<=sample:items=product(*C)
    else:
        near=set()
        for u in C[0][:min(150,len(C[0]))]:
            for v,w in zip(C[1][:10],C[2][:10]):near.add((u,v,w))
        for _ in range(sample):near.add(tuple(rng.choice(A)for A in C))
        items=sorted(near)
    for K in items:
        r=M[0].get((K[0],K[1]));s=M[1].get((K[1],K[2]));t=M[2].get((K[2],K[0]))
        if r is None or s is None or t is None:continue
        k=(-(r&s&t).bit_count(),K)
        if len(H)<cap:heapq.heappush(H,k)
        elif k>H[0]:heapq.heapreplace(H,k)
    return [(-x,k)for x,k in sorted(H,reverse=True)]

def oriented(d,K,rng,trials):
    N=extras(d,K);q=sum(map(len,N))
    if 1<<q<=trials:L=list(product((0,1),repeat=q))
    else:
        G={tuple(chain(*((v,)*len(x)for v,x in zip(U,N))))for U in product((0,1),repeat=3)}
        while len(G)<trials:G.add(tuple(rng.randrange(2)for _ in range(q)))
        L=sorted(G)
    for U in L:
        u=0;H=[]
        for x in N:H.append(U[u:u+len(x)]);u+=len(x)
        yield tuple(H)

def slices(d,n,K,G,T):
    J=[]
    for h in range(3):
        q=(h+1)%3;C=tuple(d[q]*i+j for i in K[h]for j in K[q]);E=G[h]
        J.append([(tuple(F[h].get(j,Q(0))for j in E),tuple(-F[h].get(j,Q(0))for j in C))for w,*F in T])
    return J

def dense_rank(A,q,d,S):
    R={}
    for i in S:
        e,b=A[i];z=list(e+b)
        for j,r in sorted(R.items()):
            w=z[j]
            if w:z=[x-w*y for x,y in zip(z,r)]
        u=next((k for k in range(q)if z[k]),None)
        if u is None:
            if any(z[q:]):return None
            continue
        w=z[u];z=[x/w for x in z]
        for j,r in R.items():
            w=r[u]
            if w:R[j]=[x-w*y for x,y in zip(r,z)]
        R[u]=z
    M=tuple(tuple(R[k][q+i]if k in R else Q(0)for k in range(q))for i in range(d))
    return M

def glue(T,S,M):
    out=[]
    for i,(w,*_)in enumerate(T):
        F=[]
        for h in range(3):
            u,v=S[h][i]
            F.append({j:x for j,(f,b)in enumerate(zip(M[h],v))if (x:=sum(a*c for a,c in zip(f,u))-b)})
        if all(F):out.append((w,*F))
    return out

def literal(T,S):
    return [(w,*[{i:-z for i,z in enumerate(S[h][t][1])if z}for h in range(3)])for t,(w,*_)in enumerate(T)if all(any(S[h][t][1])for h in range(3))]

def writes(f,d,T):
    with open(f,'xb')as target:
        with gzip.GzipFile(fileobj=target,mode='wb',mtime=0,filename='')as stream:
            def emit(row):stream.write((" ".join(map(str,row))+"\n").encode())
            emit(("FMMQ1",*d,len(T)))
            for w,*V in T:
                entries=[]
                for A in V:
                    d0=math.lcm(*(x.denominator for x in A.values()));w/=d0
                    entries.extend([len(A),*(k for j,x in sorted(A.items())for k in (j,int(x*d0)))])
                emit((w.numerator,w.denominator,*entries))

def factor(a,b):
    if a==0:return 0
    return (a.numerator*pow(a.denominator,-1,b))%b

def setup(f,n,cap,sample,trials,maxq,aug,maskpath=None,ambientcore=None):
    d,T=import_seed(f)
    if maskpath:
        J=json.loads(maskpath.read_text());J=J['masks'];mask=tuple(map(set,J))
    else:
        mask=tuple(set()for _ in range(3));e.verify(d,T)
    assert min(d)>=n
    rng=random.Random(9147)
    K=possible_cores(d,T,n,mask,cap,sample,rng,ambientcore)
    if not K:return d,T,K,[]
    H=[];seen=set()
    P=[Counter(j for w,*V in T for j in V[h])for h in range(3)]
    for z,k in K:
        for O in oriented(d,k,rng,trials):
            F=tuple(acyclic_ext(d,k,O,mask))
            if max(map(len,F))>maxq:continue
            if (k,F)not in seen:
                graph(d,mask,F,k);H.append((z,k,F));seen.add((k,F))
            if aug:
                A=maximal_ext(d,k,F,mask,P,rng,maxq)
                if (k,A)not in seen:
                    H.append((z,k,A));seen.add((k,A))
    return d,T,K,H

def hunt(f,n,args,maskpath=None,ambientcore=None):
    d,T,charts,H=setup(f,n,args.charts,args.sample,args.orients,args.maxext,args.augment,maskpath,ambientcore)
    print(json.dumps(dict(source=str(f),target=n,dims=d,parents=len(T),coordinate_min=charts[0][0]if charts else None,
                          coordinate_charts=len(charts),exterior_charts=len(H),sha=hashlib.sha256(f.read_bytes()).hexdigest())),flush=True)
    if not H:return
    plan=[];P=args.modulus
    tmp=None
    # Feed the finite-field scout in bounded cases; exact replays use original rational inputs.
    with subprocess.Popen([D/'exterior_flats.run',str(P),str(args.steps),str(args.seed)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)as cmd:
        # Use a writer thread so neither pipe blocks the scout.
        from threading import Thread
        errs=[]
        def write0():
            try:
                print(len(H),file=cmd.stdin)
                for i,(z,K,F)in enumerate(H):
                    print(i,len(T),n,file=cmd.stdin)
                    for h in range(3):
                        q=(h+1)%3;C=tuple(d[q]*u+v for u in K[h]for v in K[q]);E=F[h]
                        print(len(E),file=cmd.stdin)
                        for w,*V in T:print(*(factor(V[h].get(j,Q(0)),P)for j in E),*(factor(-V[h].get(j,Q(0)),P)for j in C),file=cmd.stdin)
            except Exception as ex:errs.append(ex)
            finally:cmd.stdin.close()
        job=Thread(target=write0);job.start();profiles=[]
        for l in cmd.stdout:
            z,*a=l.split()
            if z=='chart':
                a=[int(x)for x in a[:5]];profiles.append(a)
            if z=='case':
                a=list(map(int,a));i=a[0];j=1;L=[]
                for h in range(3):s=a[j];a0=a[j+1:j+1+s];j+=1+s;L.append(a0)
                assert j==len(a);plan.append((len(T)-len(set().union(*map(set,L))),i,L))
        job.join()
        assert not errs,errs
        assert cmd.wait()==0
    profiles.sort(key=lambda x:(x[2],x[1]))
    print(json.dumps(dict(source=f.name,target=n,scout_best=profiles[:8],scout_cases=len(plan),all_cases=len(profiles))),flush=True)
    plan.sort();best=charts[0][0];verified=[]
    for raw,i,L in plan[:args.replays]:
        z,K,F=H[i];Z=slices(d,n,K,F,T)
        M=[dense_rank(Z[h],len(F[h]),n*n,L[h])for h in range(3)]
        if any(m is None for m in M):
            verified.append(dict(id=i,modular=raw,reject='not rational'));continue
        U=glue(T,Z,M);e.verify((n,)*3,U)
        rr=len(U);R,log=e.reduction(U,(n,)*3)if args.reduce else (U,[])
        e.verify((n,)*3,R)
        rec=dict(id=i,literal=z,modular=raw,exact=rr,reduced=len(R),dependencies=log,fills=list(map(len,F)))
        if len(R)<best:
            best=len(R)
            rec.update(core=K,exterior=F,removed=L,
                       ring='Z'if all(w.denominator==1 and all(v.denominator==1 for A in G for v in A.values())for w,*G in R)else'Q')
            if args.export:
                p=D/f'{n}x{n}x{n}_r{best}_{rec["ring"]}_exterior-{f.name.split(".")[0]}.fmm.gz'
                writes(p,(n,)*3,R);rec['witness']=p.name
        verified.append(rec)
        print(json.dumps(dict(source=f.name,target=n,verified=rec)),flush=True)
    print(json.dumps(dict(source=f.name,target=n,coordinate=charts[0][0],exact_best=best,replays=len(verified))),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('spec',nargs='+');a.add_argument('--charts',type=int,default=10);a.add_argument('--orients',type=int,default=8)
    a.add_argument('--sample',type=int,default=1000000);a.add_argument('--maxext',type=int,default=60)
    a.add_argument('--modulus',type=int,default=101);a.add_argument('--steps',type=int,default=35);a.add_argument('--seed',type=int,default=8341)
    a.add_argument('--replays',type=int,default=8);a.add_argument('--augment',action='store_true');a.add_argument('--reduce',action='store_true');a.add_argument('--export',action='store_true')
    o=a.parse_args()
    for spec in o.spec:
        q=spec.split('::');n=int(q[0]);f=Path(q[1]);M=Path(q[2])if len(q)>2 else None
        K=(tuple(range(6,6+n)),)*3 if M else None
        hunt(f,n,o,M,K)
