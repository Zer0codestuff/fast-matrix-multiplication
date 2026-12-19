#!/usr/bin/env python3
"""Exact low-weight compatibility of a contraction-rank function with short binary codes."""
from local_factor_code_weight_replay import *
@lru_cache(maxsize=24)
def rank_translations(R,n):
    size=len(R)
    V=[sum(1<<j for j,k in enumerate(R) if k<=b) for b in range(n+1)]
    return [{t:sum(1<<(j^t) for j in bits(word)) for t in range(size)} for word in V]
def plane_bounds(T,R,m,n):
    d=R[m];D=list(R);D[m]=2;rows=[];tags=[]
    for u,v in combinations(range(1,1<<d),2):
        w=u^v
        if w<=v:continue
        X=[tuple(z if i!=m else ((z&u).bit_count()%2)|(((z&v).bit_count()%2)<<1) for i,z in enumerate(t)) for t in T]
        rows.append(' '.join(map(str,[len(tags),len(T),n,*D,*[z for t in X for z in t]])))
        tags.append((u,v))
    p=subprocess.run([str(H/'local_koszul_bulk.run')],input=chr(10).join(rows)+chr(10),capture_output=True,encoding='utf-8',check=True)
    B=[[0]*(1<<d) for _ in range(1<<d)];Q=[]
    for j,l in enumerate(p.stdout.splitlines()):
        k,b,m0,p0,r,delta=map(int,l.split());assert j==k
        u,v=tags[j];w=u^v;Q.append((u,v,b,m0,p0,r,delta))
        for a,b0 in combinations((u,v,w),2):B[a][b0]=B[b0][a]=b
    assert len(Q)==len(tags)==((1<<d)-1)*((1<<d)-2)//6
    return B,Q

@lru_cache(maxsize=500000)
def key3(a,b,c):
    G=(a,b,c,a^b,a^c,b^c,a^b^c)
    u=min(G);v=min(x for x in G if x!=u);w=min(x for x in G if x!=u and x!=v and x!=(u^v))
    return (u<<14)|(v<<7)|w

def triple_bounds(T,R,m,n):
    d=R[m];assert d==7;D=list(R);D[m]=3;rows=[];tags=[]
    for u,v in combinations(range(1,1<<d),2):
        if (u^v)<=v:continue
        for w in range(v+1,1<<d):
            if w==u^v or min(w,w^u,w^v,w^u^v)!=w:continue
            X=[tuple(z if i!=m else sum(((z&f).bit_count()%2)<<j for j,f in enumerate((u,v,w))) for i,z in enumerate(t)) for t in T]
            rows.append(' '.join(map(str,[len(tags),len(T),n,*D,*[z for t in X for z in t]])))
            tags.append((u,v,w))
    p=subprocess.run([str(H/'local_koszul_bulk.run')],input=chr(10).join(rows)+chr(10),capture_output=True,encoding='utf-8',check=True)
    B=bytearray(1<<21);Q=[]
    for j,l in enumerate(p.stdout.splitlines()):
        k,b,m0,p0,r,delta=map(int,l.split());assert j==k
        u,v,w=tags[j];x=(u<<14)|(v<<7)|w;assert not B[x] and key3(u,v,w)==x
        B[x]=b;Q.append((u,v,w,b,m0,p0,r,delta))
    assert len(Q)==len(tags)==11811
    return B,Q

def factor_requirements(path,i,m,n):
    if not path:return None
    data={}
    for l in (H/path).read_text().splitlines():
        try:u=json.loads(l)
        except json.JSONDecodeError:continue
        data[u['type']]=u
    d=data[i];q=d['K']
    row=next(x for x in q['substitution'] if x[0]==m)[3]
    cap={int(u):n-q0[0] for u,q0 in row.items()}
    for u in d.get('same_mode',{}).get('banned',{}).get(str(m),[]):cap[u]=0
    for u in d.get('same_mode',{}).get('cap1',{}).get(str(m),[]):cap[u]=min(cap.get(u,n),1)
    groups=[]
    for mode,P,h in d.get('same_mode',{}).get('plane_certificates',[]):
        if mode==m:groups.append((P,n-h[0]))
    return cap,groups

def try_map(cols,R,budget=None,B2=None,B3=None,factor=None):
    n=len(cols);c=len(R).bit_length()-1;size=1<<c
    lab=[0]
    for j in range(1,1<<n):
        q=(j&-j).bit_length()-1;lab.append(lab[j^(1<<q)]^cols[q])
    L=[j for j,v in enumerate(lab) if not v];assert len(L)==size
    W={x:x.bit_count() for x in L}
    B=[];src=[0];occ={0}
    for t in sorted(L,key=lambda x:(W[x],x)):
        if t in occ:continue
        B.append(t);src.extend(u^t for u in list(src));occ.update(src)
    assert len(B)==c
    # Before choosing the next image, all rank constraints on its
    # newly assigned coset are in this fixed sorted order.
    cons=[]
    for i,b in enumerate(B):
        cons.append(sorted((W[u^b],j) for j,u in enumerate(src[:1<<i])))
    P=rank_translations(tuple(R),n)
    C2=[]
    if B2:
      b=max(max(q) for q in B2)
      for i in range(c):
        k=1<<i
        C2.append([(x,y-k,(src[x]|src[y]).bit_count()) for x in range(1,k) for y in range(k,2*k)
                   if y<y^x and (src[x]|src[y]).bit_count()<b])
    C3=[]
    if B3:
      b=max(B3)
      for i in range(c):
        k=1<<i
        C3.append([(x,y,z-k,(src[x]|src[y]|src[z]).bit_count()) for x,y in combinations(range(1,k),2)
                   if (x^y)>y for z in range(k,2*k) if z==min(z,z^x,z^y,z^x^y) and (src[x]|src[y]|src[z]).bit_count()<b])
    if factor:
        cap,rules=factor
        signatures=Counter(sum(((w>>j)&1)<<i for i,w in enumerate(B)) for j in range(n))
        req=[]
        for i in range(c+1):
            Q=defaultdict(list)
            for x,k in signatures.items():Q[x&((1<<i)-1)].append(k)
            req.append({x:sorted(V,reverse=True) for x,V in Q.items()})
        def partial(i,U):
            target=[U[1<<j] for j in range(i)]
            C=defaultdict(list)
            Z={}
            for u,cp in cap.items():
                if cp<=0:continue
                v=sum(((u&w).bit_count()%2)<<j for j,w in enumerate(target))
                C[v].append(cp);Z[v]=u
            for x,needed in req[i].items():
                W=sorted(C[x],reverse=True)
                if len(W)<len(needed) or any(a>b for a,b in zip(needed,W)):return False
            if i==c:
                R0={Z[x]:w for x,w in signatures.items()}
                if any(sum(R0.get(u,0) for u in P)>h for P,h in rules):return False
            return True
    trials=0;seen=set()
    def f(i,U):
        nonlocal trials
        if factor and i>=c-2 and not partial(i,U):return None
        if i==c:return U
        if budget is not None and trials>budget:return False
        for x in U:assert x<size
        v=((1<<size)-1)^sum(1<<x for x in U)
        for w,j in cons[i]:
            v&=P[w][U[j]]
            if not v:return None
        for u in bits(v):
            trials+=1
            if C2 and any(B2[U[x]][U[y]^u]>k for x,y,k in C2[i]):continue
            if C3 and any(B3[key3(U[x],U[y],U[z]^u)]>k for x,y,z,k in C3[i]):continue
            q=f(i+1,U+[x^u for x in U])
            if q is False or q is not None:return q
        return None
    X=f(0,[0])
    if X is not None and X is not False:
        assert len(set(X))==len(X)==size and all(R[y]<=W[x] for x,y in zip(src,X))
    return X,trials

def main(args):
    F=json.loads((H/args.classes).read_text());W=spectra(args.rank)
    for i in args.ids:
      d=F[i];m=args.mode;R=ranks(d['terms'],d['rank_type'],m);n=args.rank
      E=[sum(a<=w for a in R) for w in range(n+1)]
      P=[]
      for du,A,c in W:
        s=0
        for a,b in zip(A,E):
            s+=a
            if s>b:break
        else:P.append((du,A,c))
      stem=f'local_factor_code_isom_n{n}_type{i}_m{m}'
      base=H/f'{stem}.json';previous={}
      advanced=H/f'{stem}_pairs.json'
      if args.pairs and args.reuse and advanced.exists():base=advanced
      if args.pairs and base.exists():
         q=json.loads(base.read_text());assert q['type']==i and q['mode']==m
         previous={tuple(D):(s,t,x) for D,s,t,x in q['models']}
      L=list(previous) if args.pairs and base.exists() and q['full_census'] else None
      if L is None:
        I=''.join(' '.join(map(str,[0,*d[1:]]))+chr(10) for d,A,c in P)
        a=subprocess.run([str(H/'local_factor_code_isom.run'),str(n)],input=I,encoding='utf-8',capture_output=True,check=True)
        print(i,'spectral',len(P),a.stderr.strip(),flush=True)
        L=[tuple(map(int,l.split())) for l in a.stdout.splitlines()]
      B2,Q=plane_bounds(d['terms'],d['rank_type'],m,n) if args.pairs else (None,None)
      if B2:print(i,'plane histogram',dict(Counter(x[2] for x in Q)),flush=True)
      B3,Q3=triple_bounds(d['terms'],d['rank_type'],m,n) if args.triples else (None,None)
      if B3:print(i,'triple histogram',dict(Counter(x[3] for x in Q3)),flush=True)
      results=[];count=Counter();t0=time.monotonic()
      factor=factor_requirements(args.factor_cuts,i,m,n)
      if factor:print(i,'primal factor caps',dict(Counter(factor[0].values())),'plane cuts',len(factor[1]),flush=True)
      for D in L:
        C=[j for j,k in enumerate(D) for _ in range(k)]
        assert len(C)==n
        old=previous.get(D)
        if old is not None and old[0]=='impossible':x,t=None,0
        else:x,t=try_map(C,R,args.budget,B2,B3,factor)
        state='unknown' if x is False else 'impossible' if x is None else 'compatible'
        count[state]+=1;count['trials']+=t
        results.append((D,state,t,x))
        if args.first and state=='compatible':break
      name=H/(stem+('_triple_factors' if args.triples and factor else '_factors' if factor else '_triples' if args.triples else '_pairs' if args.pairs else '')+'.json')
      name.write_text(json.dumps({'type':i,'mode':m,'rank':n,'counts':count,'class_count':len(L),
                                  'full_census':len(results)==len(L),'models':results,'plane_certificate':Q,'triple_certificate':Q3,'primal_factor_constraints':factor},separators=(',',':'))+chr(10))
      print(i,count,'time',round(time.monotonic()-t0,3),flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--classes',default='pair49_deep_removals_classified_n12_nested7.json')
    a.add_argument('--rank',type=int,default=11);a.add_argument('--mode',type=int,default=0);a.add_argument('--budget',type=int,default=1000000)
    a.add_argument('--first',action='store_true');a.add_argument('--pairs',action='store_true');a.add_argument('--reuse',action='store_true');a.add_argument('--triples',action='store_true');a.add_argument('--factor-cuts');a.add_argument('ids',type=int,nargs='+');args=a.parse_args();args.pairs|=args.triples;main(args)
