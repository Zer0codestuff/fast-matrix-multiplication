"""Rank-one splicing across an exact common-factor group and an external product."""
from collections import defaultdict,Counter
from pathlib import Path
from fractions import Fraction as F
import sys,json,time,gzip,hashlib
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from merge_weighted_pairs_exact import load,read,norm,normalize,write
P=1_000_000_007

def upd(X,Y,s,p):
    for i,w in Y.items():
        u=X.get(i,0)+s*w
        if p:u%=p
        if u:X[i]=u
        else:X.pop(i,None)

def mat(V,p=None):
    R={}
    for i,T in enumerate(V):
        U={j:(w%p if p else w)for j,w in T if (w%p if p else w)};C={i:1 if p else F(1)}
        while U:
            j=min(U);w=U[j]
            if j in R:
                X,Y=R[j];upd(U,X,-w,p);upd(C,Y,-w,p);continue
            v=pow(w,-1,p) if p else F(1,w)
            R[j]=({k:q*v%p if p else q*v for k,q in U.items()},{k:q*v%p if p else q*v for k,q in C.items()});break
        else:return None
    return R

def expand(b,R,p=None):
    X={i:(u%p if p else u)for i,u in b if (u%p if p else u)};Q={}
    while X:
        i=min(X);u=X[i]
        if i not in R:return None
        Y,C=R[i];upd(X,Y,-u,p);upd(Q,C,u,p)
    return Q

def run(path,make):
    start=time.monotonic();with_tags=path.with_name(path.name.removesuffix('.txt.gz')+'-tags.json');tags=json.loads(with_tags.read_text()) if with_tags.exists() else None
    with gzip.open(path,'rt')as f:S,n=load(f);T=tuple(read(l)for l in f)
    assert len(T)==n;bits=(1<<n)-1;occ=[]
    for j in range(3):
        O=[0]*(S[j]*S[(j+1)%3])
        for i,(w,F0)in enumerate(T):
            b=1<<i
            for u,v in F0[j]:O[u]|=b
        occ.append(O)
    cases=[];stage=[]
    for j in range(3):
        a,b=(j+1)%3,(j+2)%3;G=defaultdict(list);counts=Counter()
        for i,(w,F0)in enumerate(T):
            V,c=norm(F0[j]);G[V].append((i,w*c))
        for g in G.values():
            if len(g)<2:continue
            counts['common_factor_groups']+=1
            hidden=sum(1<<i for i,w in g);cand=bits^hidden
            for d0 in (a,b):
                allowed={u for i,w in g for u,v in T[i][1][d0]};bad=0
                for i,v in enumerate(occ[d0]):
                    if i not in allowed:bad|=v
                cand&=bits^bad
            if not cand:continue
            counts['passing_support_groups']+=1;counts['passing_support_terms']+=cand.bit_count()
            U=[T[i][1][a]for i,w in g];V=[T[i][1][b]for i,w in g];Ra,Rb=mat(U,P),mat(V,P)
            if Ra is None or Rb is None:counts['group_matrix_mod_unresolved']+=1;continue
            inv={i:pow(w.numerator,-1,P)*w.denominator%P for i,(_,w) in enumerate(g)};Q=None
            while cand:
                q=cand&-cand;cand^=q;k=q.bit_length()-1
                he=expand(T[k][1][a],Ra,P)
                if he is None:continue
                je=expand(T[k][1][b],Rb,P)
                if je is None:continue
                counts['passing_mod_linear_terms']+=1
                s=sum(h*je.get(i,0)*inv[i]for i,h in he.items())%P
                # Always audit memberships exactly, even when the modular contraction is zero.
                if Q is None:Q=mat(U),mat(V)
                H=expand(T[k][1][a],Q[0]);J=expand(T[k][1][b],Q[1]);
                if H is None or J is None:counts['false_mod_membership']+=1;continue
                w0=sum(h*J.get(i,0)/g[i][1] for i,h in H.items());assert bool(s) is False or w0
                if not w0:counts['true_membership_but_no_splice']+=1;continue
                counts['exact_splices']+=1
                cases.append(dict(leg=j,group=[i for i,w in g],target=k,intersection=str(w0),gs=list(map(lambda x:str(x[1]),g)),beta=[[i,str(v)]for i,v in sorted(H.items())],gamma=[[i,str(v)]for i,v in sorted(J.items())],tags=[tags[i] for i,w in g]+[tags[k]] if tags else None))
        stage.append(dict(leg=j,counts=dict(counts)));print(stage[-1],time.monotonic()-start,flush=True)
    cases.sort(key=lambda t:(len(t['group']),t['target'],t['leg'],t['group']));best=[];gone=set()
    for q in cases:
        H=set(q['group'])|{q['target']}
        if not gone&H:best.append(q);gone|=H
    out=dict(artifact=path.name,shape=S,rank=n,scope='one exact same-factor group spliced with one external rank-one component, no global optimality claim',stage=stage,cases=cases,disjoint=best,elapsed=time.monotonic()-start)
    (HERE/f'B-E51-RANKONE-SPLICE-{path.name.removesuffix(".txt.gz")}.json').write_text(json.dumps(out,indent=2)+'\n')
    print('exact candidates',len(cases),'disjoint',len(best),flush=True)
    if make and best:materialize(T,S,path,best)

def materialize(T,S,path,L):
    gone=set();out=[];total=0
    for V in L:
        G,K,j=V['group'],V['target'],V['leg'];a,b=(j+1)%3,(j+2)%3;Q=V['group']+[K];assert not gone.intersection(Q);gone.update(Q);lam=1/F(V['intersection'])
        A=norm(T[G[0]][1][j])[0];D=list(map(F,V['gs']));x,y=({i:F(w)for i,w in V[m]}for m in ('beta','gamma'));d={i:v/D[i] for i,v in x.items()};p0=min(d)
        X,Y=T[K][1][a],T[K][1][b];wp=T[K][0];Aext={k:wp*w for k,w in T[K][1][j]};upd(Aext,A,lam,None)
        def put(f):
            nonlocal total
            U=[None]*3;w=F(1)
            for k,M in enumerate(f):
                q,V=normalize(dict(M));w*=q;U[k]=V
            if w:out.append((w,tuple(U)));total+=1
        F0=[None]*3;F0[a]=X;F0[b]=Y;F0[j]=Aext;put(F0)
        for i,t in enumerate(G):
            if i==p0:continue
            B={k:D[i]*w for k,w in T[t][1][a]};C=dict(T[t][1][b]);upd(B,X,-lam*y.get(i,0),None);upd(C,T[G[p0]][1][b],-d.get(i,0)/d[p0],None)
            F0=[None]*3;F0[j]=A;F0[a]=B;F0[b]=C;put(F0)
    new=[u for i,u in enumerate(T)if i not in gone]+out;r=len(new);assert r<=len(T)-len(L)
    name='x'.join(map(str,S))+f'_m{r}_Q_B-E51-rankone-spliced.txt.gz';h=hashlib.sha256()
    with gzip.GzipFile(filename=str(HERE/name),mode='wb',mtime=0,compresslevel=5) as w:
        def put(v):h.update(v);w.write(v)
        put(f'FMMQ1 {" ".join(map(str,S))} {r}\n'.encode())
        class Sink:
            def write(self,v):put(v)
        for q,U in new:write(Sink(),q,U)
    print('materialized',name,r,h.hexdigest(),flush=True)
if __name__=='__main__':run(Path(sys.argv[1]),'--archive' in sys.argv)
