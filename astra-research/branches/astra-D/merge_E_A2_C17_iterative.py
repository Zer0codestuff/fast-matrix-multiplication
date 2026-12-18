"""Independently prune common-pair merges to closure on the combined A2/E12/C17 witness."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,gzip,math,json,sys
from collections import defaultdict, Counter
D=Path(__file__).resolve().parent
def normalized(F):
    if not F:return Q(0),()
    p=math.lcm(*(v.denominator for _,v in F))
    q=[(i,int(p*v)) for i,v in F]
    g=math.gcd(*(a for i,a in q))*(1 if q[0][1]>0 else -1)
    return Q(g,p),tuple((i,c//g) for i,c in q)
def load(q):
    b=gzip.decompress(Path(q).read_bytes());h,*rows=b.splitlines();d=tuple(map(int,h.split()[1:4]));assert len(rows)==int(h.split()[4])
    F=[]
    for r in rows:
        L=list(map(int,r.split())); w=Q(*L[:2]);j=2;T=[]
        for k in range(3):
            s=L[j];j+=1;G=list(zip(L[j:j+2*s:2],L[j+1:j+2*s:2]));j+=2*s
            g=math.gcd(*(x for i,x in G))*(1 if G[0][1]>0 else -1);T.append(tuple((i,c//g) for i,c in G));w*=g
        assert j==len(L)
        F.append((w,*T))
    return d,F,hashlib.sha256(b).hexdigest()
def scan(T):
    T=dict(enumerate(T));logs=[]
    while True:
        before=len(T);events=[]
        for ax in range(3):
            b,c=(ax+1)%3,(ax+2)%3
            G=defaultdict(list)
            for i,(w,*s) in T.items():G[s[b],s[c]].append(i)
            for (p,q),ids in G.items():
                if len(ids)<2:continue
                F=defaultdict(Q)
                for i in ids:
                    w,*S=T.pop(i)
                    for j,v in S[ax]:F[j]+=w*v
                raw=sorted((i,w) for i,w in F.items() if w)
                w,r=normalized(raw)
                if w:
                    f=[None]*3;f[ax],f[b],f[c]=r,p,q
                    T[ids[0]]=(w,*f)
                events.append(dict(axis=ax,merged=ids,cancelled=not bool(w)))
        if before==len(T):break
        logs.append(events)
    return T,logs
def relation_rank(C):
    B={};K=[]
    for j,f in enumerate(C):
        u={i:Q(x) for i,x in f}
        v={j:Q(1)}
        for p,(x,y) in B.items():
            a=u.get(p,0)
            if a:
                for k,s in x.items():
                    z=u.get(k,0)-a*s
                    if z:u[k]=z
                    else:u.pop(k,None)
                for k,s in y.items():v[k]=v.get(k,0)-a*s
        if not u:K.append(v);continue
        p=min(u);a=u[p]
        B[p]=({k:w/a for k,w in u.items()},{k:w/a for k,w in v.items() if w})
    return len(B)
def check_single(T):
    ans=[]
    for a in range(3):
        x,y=(a+1)%3,(a+2)%3
        G=defaultdict(list)
        for i,(w,*f) in T.items():G[f[a]].append(i)
        for ids in G.values():
            if len(ids)<2:continue
            R=[relation_rank([T[i][k+1] for i in ids]) for k in (x,y)]
            if min(R)<len(ids):ans.append(dict(axis=a,ids=ids,side_spans=R))
    return ans
def write(p,d,T):
    with p.open('wb') as f,gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0,compresslevel=6) as z:
        def line(xx):z.write((' '.join(map(str,xx))+'\n').encode())
        line(['FMMQ1',*d,len(T)])
        for k in sorted(T):
            w,*f=T[k];r=[w.numerator,w.denominator]
            for g in f:r.extend([len(g),*[x for q in g for x in q]])
            line(r)
    return hashlib.sha256(gzip.decompress(p.read_bytes())).hexdigest()
if __name__=='__main__':
    d,X,h=load(sys.argv[1]);T,r=scan(X)
    dmax=check_single(T)
    fname='x'.join(map(str,d))+f'_m{len(T)}_Q_EA2_C17_itermerge.txt.gz'
    H=write(D/fname,d,T)
    o=dict(source=Path(sys.argv[1]).name,old_rank=len(X),rank=len(T),old_sha=h,new_sha=H,file=fname,
        pass_deaths=[sum(len(x['merged'])-int(not x['cancelled']) for x in y) for y in r],merge_events=r,
        additional_single_factor_rank_drop_candidates=dmax)
    (D/'audit_E_A2_C17_d20_batchmerge_results.json').write_text(json.dumps(o,indent=2)+'\n')
    print({k:v if k not in ('merge_events',) else 'saved' for k,v in o.items()},flush=True)
