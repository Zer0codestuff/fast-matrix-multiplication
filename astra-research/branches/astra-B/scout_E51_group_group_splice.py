"""Search common-factor groups for simultaneous rank-one extraction via intersections."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import gzip,sys,json,time,hashlib
from scout_E43_local_multicolor_pair import eliminate
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from merge_weighted_pairs_exact import load,read,norm,normalize,write
P=1_000_000_007

def union(V):
    m=0;q={}
    for i,W in enumerate(V):
        for k,w in W:
            if w:m|=1<<k;q[k]=q.get(k,0)|(1<<i)
    return m,q

def can(G,H):
    gm,D=G;hm,_=H
    if not gm&hm:return False
    if gm&~hm==0:return True
    X=gm&~hm;V=[];used=0
    while X:
        k=X&-X;X^=k;a=D[k.bit_length()-1];V.append(a);used|=a
    if not used:return True
    changed=True
    while changed:
        changed=False
        for x in V:
            m=x&used
            if m and m&(m-1)==0:used^=m;changed=True
        if not used:break
    # Zero coordinates of vectors in the constrained span have been proved;
    # a free column never recorded in `used` is always still possible.
    all_cols=0
    for a in D.values():all_cols|=a
    seen=0
    for a in V:seen|=a
    return bool(used or seen!=all_cols)

def cross(a,b,p=None):
    X={i:dict(q) for i,q in enumerate(a)}
    for i,q in enumerate(b,len(a)):X[i]={j:-v for j,v in q}
    r,L=eliminate(X,p)
    return [V for u,V in L]

def dot(x,y,scale,shift,p=None):
    z=0
    for i,w in enumerate(scale):
        j=i+shift;a=x.get(j,0);b=y.get(j,0)
        if a and b:z+=a*b*(pow(w.numerator,-1,p)*w.denominator if p else 1/w)
    return z%p if p else z

def mix(L):
    yield from L
    for A,B in combinations(L,2):
        for c in (1,2):yield {i:A.get(i,0)+c*B.get(i,0)for i in set(A)|set(B) if A.get(i,0)+c*B.get(i,0)}

def chosen(Y,Z,W,V):
    d=len(W)
    if not any(dot(X,C,W,0) for X in Y for C in Z) or not any(dot(X,C,V,d) for X in Y for C in Z):return None
    for X in mix(Y):
        for C in mix(Z):
            a=dot(X,C,W,0);b=dot(X,C,V,d)
            if a and b:return X,C,a,b
    raise ArithmeticError('simultaneous nonzero polynomial witness not found')

def run(path,make):
    start=time.monotonic();with_tags=path.with_name(path.name.removesuffix('.txt.gz')+'-tags.json');tags=json.loads(with_tags.read_text()) if with_tags.exists() else None
    with gzip.open(path,'rt')as f:S,n=load(f);T=tuple(read(l)for l in f)
    assert len(T)==n;out=[];all=[]
    for mode in range(3):
        a,b=(mode+1)%3,(mode+2)%3;G=defaultdict(list);cnt=Counter()
        for i,(w,F0)in enumerate(T):
            U,s=norm(F0[mode]);G[U].append((i,w*s))
        W=[]
        for U,J in G.items():
            if len(J)<2:continue
            ma,mb=[[T[i][1][j]for i,w in J]for j in (a,b)];W.append((J,ma,mb,union(ma),union(mb)))
        cnt['groups']=len(W)
        for g,h in combinations(W,2):
            G,B1,C1,bs,cs=g;H,B2,C2,bt,ct=h
            if not (can(bs,bt)and can(bt,bs)and can(cs,ct)and can(ct,cs)):continue
            cnt['support_peel_pass']+=1
            A=cross(B1,B2,P)
            if not A:continue
            B=cross(C1,C2,P)
            if not B:continue
            cnt['mod_cross_both']+=1
            AI,BI=cross(B1,B2),cross(C1,C2)
            if not AI or not BI:continue
            cnt['Q_cross_both']+=1;G_w=[w for i,w in G];H_w=[w for i,w in H];J=chosen(AI,BI,G_w,H_w)
            if J is None:continue
            x,y,u,v=J;cnt['exact_splices']+=1
            gg=[i for i,w in G];hh=[i for i,w in H]
            all.append(dict(mode=mode,groups=[gg,hh],tags=[[tags[i]for i in Q]for Q in [gg,hh]] if tags else None,weight=[[str(w)for i,w in J]for J in (G,H)],lambda_inv=[str(u),str(v)],beta=[[i,str(s)]for i,s in sorted(x.items())],gamma=[[i,str(s)]for i,s in sorted(y.items())]))
        out.append(dict(mode=mode,counts=dict(cnt)));print(out[-1],time.monotonic()-start,flush=True)
    gone=set();W=[]
    for q in sorted(all,key=lambda q:(sum(map(len,q['groups'])),q['mode'],q['groups'])):
        X=set().union(*q['groups'])
        if not X&gone:W.append(q);gone|=X
    J=dict(archive=path.name,shape=S,rank=n,scope='two common-factor groups with simultaneous exact opposite-span intersection and nonzero bilinear extraction in both',scan=out,candidates=all,disjoint=W,elapsed=time.monotonic()-start)
    (HERE/f'B-E51-GROUP-GROUP-SPLICE-{path.name.removesuffix(".txt.gz")}.json').write_text(json.dumps(J,indent=2)+'\n')
    print('exact',len(all),'disjoint',len(W),flush=True)
    if make and W:export(T,S,W)

def lin(V):
    D={}
    for w,U in V:
        for i,c in U:D[i]=D.get(i,F(0))+w*c
    return {i:w for i,w in D.items()if w}

def export(T,S,W):
    gone=set();survive=[]
    for Q in W:
        j=Q['mode'];a,b=(j+1)%3,(j+2)%3;G,H=Q['groups'];I=G+H;assert not gone.intersection(I);gone.update(I);r=F(Q['lambda_inv'][0]);s=F(Q['lambda_inv'][1]);X={i:F(x)for i,x in Q['beta']};Y={i:F(y)for i,y in Q['gamma']};WW=[[F(w)for w in V]for V in Q['weight']]
        U=lin([(v,T[I[i]][1][a])for i,v in X.items()if i<len(G)]);V=lin([(v,T[I[i]][1][b])for i,v in Y.items()if i<len(G)])
        assert U==lin([(v,T[I[i]][1][a])for i,v in X.items()if i>=len(G)]) and V==lin([(v,T[I[i]][1][b])for i,v in Y.items()if i>=len(G)])
        def put(F0):
            w=F(1);J=[]
            for T0 in F0:
                x,Y0=normalize(dict(T0));w*=x;J.append(Y0)
            if w:survive.append((w,tuple(J)))
        def append(A,B,C):
            F0=[None]*3;F0[j]=A;F0[a]=B;F0[b]=C;put(F0)
        A=norm(T[G[0]][1][j])[0];B=norm(T[H[0]][1][j])[0];append(lin([(1/r,A),(1/s,B)]),U,V)
        s0=0
        for J0,w,t0,Ax in ((G,WW[0],r,A),(H,WW[1],s,B)):
            hh={i:X.get(s0+i,0)/w[i]for i in range(len(J0))};p0=min(i for i,v in hh.items()if v);C0=T[J0[p0]][1][b]
            for i,k in enumerate(J0):
                if i==p0:continue
                V_i=lin([(w[i],T[k][1][a]),(-Y.get(s0+i,0)/t0,U.items())]);W_i=lin([(1,T[k][1][b]),(-hh[i]/hh[p0],C0)]);append(Ax,V_i,W_i)
            s0+=len(J0)
    V=[x for i,x in enumerate(T)if i not in gone]+survive;assert len(V)<=len(T)-len(W)
    filename='x'.join(map(str,S))+f'_m{len(V)}_Q_B-E51-group-spliced.txt.gz';h=hashlib.sha256()
    with gzip.GzipFile(filename=str(HERE/filename),mode='wb',mtime=0,compresslevel=5) as f:
        class Sink:
            def write(self,v):h.update(v);f.write(v)
        w=Sink();w.write(f'FMMQ1 {" ".join(map(str,S))} {len(V)}\n'.encode())
        for a,b in V:write(w,a,b)
    print('materialized',filename,len(V),h.hexdigest(),flush=True)

if __name__=='__main__':run(Path(sys.argv[1]),'--archive' in sys.argv)
