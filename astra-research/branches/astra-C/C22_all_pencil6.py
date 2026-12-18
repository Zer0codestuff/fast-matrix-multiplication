"""All six-column supports with a two-dimensional leg (up to modular-screen degeneracy)."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import subprocess,sys,json
import numpy as np
from C22_pair_optimize import BASE,wire_read
from lita_exact_block_rank import dense,chart,write
from C22_pencil6 import run_pencil
p=65521

def project(rows,ax,d,seed):
    n=max(max(t[1+ax][::2]) for t in rows)+1
    U=np.random.default_rng(seed).integers(0,p,size=(n,d),dtype=np.int64)
    return np.array([np.array(t[1+ax][1::2],dtype=object).dot(U[list(t[1+ax][::2])])%p for t in rows]).astype(np.int64)

def echelon(U):
    V=[]
    for x in U:
        x=x.copy()
        for k,r in V:x=(x-x[k]*r)%p
        J=np.flatnonzero(x)
        if len(J):
            k=int(J[0]);V.append((k,x*pow(int(x[k]),-1,p)%p))
    return V

def residual(P,V):
    Q=P.copy()
    for k,w in V:Q=(Q-Q[...,k,None]*w)%p
    return Q

def parallel(P,Q):
    nz=P.any(axis=1);j=np.argmax(P!=0,axis=1);r=np.arange(len(P));return (~nz)|~((P*Q[r,j,None]-Q*P[r,j,None])%p).any(axis=1)

def run(f,tag):
    dims,D=wire_read(f);N=len(D);R=[project(D,a,7,1300+a) for a in range(3)];dead=set();repl=[];steps=[];ct=Counter()
    for ax in range(3):
        b,c=(ax+1)%3,(ax+2)%3;V,W=R[b],R[c];gg=defaultdict(list)
        for i,r in enumerate(D):gg[r[1+ax]].append(i)
        G=list(gg.values());gd={i:j for j,t in enumerate(G) for i in t};L=[g[0] for g in G]
        # Distinct projective directions, including all 4+1+... patterns.
        rng=np.random.default_rng(8822+ax);m=(65521,65519);n=max(max(D[i][1+ax][::2]) for i in L)+1
        P=[]
        for mod in m:
            h=rng.integers(0,mod,size=(n,3),dtype=np.int64)
            P.append([np.array(D[i][1+ax][1::2],dtype=object).dot(h[list(D[i][1+ax][::2])])%mod for i in L]);
        inp='\n'.join([str(len(G))]+[' '.join(map(str,(len(G[j]),*u,*v))) for j,(u,v) in enumerate(zip(*P))])
        t=subprocess.run([str(BASE/'C22_stream_lines.run')],input=inp,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
        seen=set();local=set()
        def test(ids,pattern):
            ids=tuple(sorted(map(int,ids)))
            if ids in seen or dead.intersection(ids):return
            seen.add(ids);ct[f'axis{ax}-{pattern}-tested']+=1
            if len(echelon(V[list(ids)]))>=6 or len(echelon(W[list(ids)]))>=6:return
            ct[f'axis{ax}-{pattern}-shortlisted']+=1
            T=[(D[i][0],D[i][ax+1],D[i][b+1],D[i][c+1]) for i in ids]
            U,shape,status=run_pencil(T);ct[f'axis{ax}-{shape}-{status}']+=1
            if U is None:return
            dead.update(ids)
            for w,x,y,z in U:
                Q=[None,None,None];Q[ax],Q[b],Q[c]=x,y,z;repl.append((w,*Q))
            steps.append(dict(axis=ax,ids=ids,shape=shape,status=status,pattern=pattern));print('SUCCESS',steps[-1],flush=True)
        def testline(J):
            K=sorted(i for k in J for i in G[k]);ct[f'axis{ax}-lines']+=1
            for u in combinations(K,6):
                sizes=Counter(gd[i] for i in u)
                if len(sizes)>=3:test(u,'+'.join(map(str,sorted(sizes.values(),reverse=True))))
        for j in t.stdout.splitlines():
            J=tuple(sorted(map(int,j.split())));basis,_=chart([dense(D[L[k]][ax+1]) for k in J]);
            if len(basis)==2:testline(J);continue
            ct[f'axis{ax}-projection-collision']+=1
            for i,j in combinations(J,2):
                verified=[]
                for k in J:
                    B,_=chart([dense(D[L[h]][ax+1]) for h in (i,j,k)])
                    if len(B)==2:verified.append(k)
                if len(verified)>=3 and sum(len(G[k]) for k in verified)>=6:testline(verified)
        # Explicit recovery for projection pairs collapsed modulo either prime.
        for pair in t.stderr.splitlines():
            i,j=map(int,pair.split());ct[f'axis{ax}-collapsed-pair']+=1
            B,_=chart([dense(D[L[k]][ax+1]) for k in (i,j)]);assert len(B)==2
            E=echelon(R[ax][[L[i],L[j]]]);Z=np.array(L,dtype=np.int64)
            K=list(range(len(G))) if len(E)<2 else np.flatnonzero(~residual(R[ax][Z],E).any(axis=1))
            Q=[]
            for h in K:
                H,_=chart([dense(D[L[k]][ax+1]) for k in (i,j,h)])
                if len(H)==2:Q.extend(G[h])
            if len(Q)<6:continue
            for u in combinations(Q,6):
                sizes=Counter(gd[k] for k in u)
                if len(sizes)>=3:test(u,'+'.join(map(str,sorted(sizes.values(),reverse=True))))
        # Two directions, split 4+1: eliminate four-row spans in both other legs via batched mod arithmetic.
        for j,g in enumerate(G):
            if len(g)<5:continue
            for u in combinations(g,5):
                K,E=echelon(V[list(u)]),echelon(W[list(u)]);Fv,Fw=residual(V,K),residual(W,E)
                f1=(~Fv.any(axis=1)) if len(K)==5 else np.ones(N,dtype=bool)
                f2=(~Fw.any(axis=1)) if len(E)==5 else np.ones(N,dtype=bool)
                for i in np.flatnonzero(f1&f2):
                    if gd[i]!=j:test((*u,i),'5+1')
        # Two directions, split 3+2: after projecting out three rows, the remaining two must be parallel.
        pairs=[(i,j) for g in G for i,j in combinations(g,2)];a=np.array([i for i,j in pairs],dtype=np.int64);b0=np.array([j for i,j in pairs],dtype=np.int64)
        for h,g in enumerate(G):
            if len(g)<4:continue
            for u in combinations(g,4):
                K,E=echelon(V[list(u)]),echelon(W[list(u)]);Fv,Fw=residual(V,K),residual(W,E)
                j1=parallel(Fv[a],Fv[b0]) if len(K)==4 else np.ones(len(a),dtype=bool)
                j2=parallel(Fw[a],Fw[b0]) if len(E)==4 else np.ones(len(a),dtype=bool)
                for k in np.flatnonzero(j1&j2):
                    i,j=pairs[k]
                    if gd[i]!=h:test((*u,i,j),'4+2')
        # 3+3. In the quotient by three independent rows, another triplet must be dependent.
        tr=[tr for g in G for tr in combinations(g,3)]
        def rank3_below(U):
            X,Y,Z=U[:,0,:],U[:,1,:],U[:,2,:];z=np.arange(len(X));i=np.argmax(X!=0,axis=1)
            V=(Y*X[z,i,None]-X*Y[z,i,None])%p;W0=(Z*X[z,i,None]-X*Z[z,i,None])%p
            return ~X.any(axis=1)|parallel(V,W0)
        if tr:
            TA=np.array(tr,dtype=np.int64)
            for h,g in enumerate(G):
                if len(g)<3:continue
                for u in combinations(g,3):
                    K,E=echelon(V[list(u)]),echelon(W[list(u)]);Fv,Fw=residual(V,K),residual(W,E)
                    j1=rank3_below(Fv[TA]) if len(K)==3 else np.ones(len(tr),dtype=bool)
                    j2=rank3_below(Fw[TA]) if len(E)==3 else np.ones(len(tr),dtype=bool)
                    for k in np.flatnonzero(j1&j2):
                        vv=tr[k]
                        if gd[vv[0]]!=h:test((*u,*vv),'3+3')
        print('axis done',ax,dict(ct),flush=True)
    out=dict(input=f.name,count_old=N,count_new=N-len(dead)+len(repl),counts=dict(ct),steps=steps)
    if dead:
        F=BASE/('22x28x28_m'+str(out['count_new'])+'_C22_all_pencil6_'+tag+'_Q.txt.gz');write(F,dims,[r for i,r in enumerate(D) if i not in dead]+repl);out['output']=F.name
    (BASE/f'C-FMM-24-all-pencil6-{tag}.json').write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':run(Path(sys.argv[1]),sys.argv[2])
