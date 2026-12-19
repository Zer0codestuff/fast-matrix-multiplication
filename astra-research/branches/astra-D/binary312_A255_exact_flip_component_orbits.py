"""Finite two/three-term binary move orbits and explicitly realizable cross-component contacts."""
from binary312_trade_census import *
from binary312_patch_relations import reduce
from itertools import combinations
from collections import deque,Counter,defaultdict
from hashlib import sha256

def neighbors(S):
    n=len(S);G=defaultdict(list)
    for i,t in enumerate(S):
        for h in range(3):G[h,t[h]].append(i)
    for (h,w),L in G.items():
        a,b=(h+1)%3,(h+2)%3
        for i,j in combinations(L,2):
            A=list(S[i]);B=list(S[j]);A[a]^=B[a];B[b]^=A[b]
            yield (i,j),(tuple(A),tuple(B)),('flip',h,i,j,0)
            A=list(S[i]);B=list(S[j]);B[a]^=A[a];A[b]^=B[b]
            yield (i,j),(tuple(A),tuple(B)),('flip',h,i,j,1)
            for u in (a,b):
                k=3-h-u;v=S[i][u]^S[j][u]
                if not v:continue
                for l in G.get((u,v),[]):
                    if l in (i,j):continue
                    I=(i,j,l)
                    for g in range(3):
                        W=[list(S[t])for t in I]
                        W[g][h]=S[i][h]^S[l][h];W[g][u]=S[l][u]
                        for r in range(3):
                            if r!=g:W[r][k]^=S[I[g]][k]
                        yield I,tuple(map(tuple,W)),('triple',h,u,i,j,l,g)

def fields(S):
    G=defaultdict(list)
    for i,t in enumerate(S):
        for h in range(3):G[h,t[h]].append(i)
    for (h,w),L in G.items():
        yield('closed',h,w),G[h,w][0]
        if len(L)==1:continue
        for i,j in combinations(L,2):
            for a in range(3):
                if a==h:continue
                v=S[i][a]^S[j][a]
                if v:yield ('open',a,v),(h,i,j)
def run(T,part,maxnodes):
    S=tuple(sorted(T));start=S
    candid=deque([S]);seen={S};state=[]
    contacts={};peak=0;good=None;exhausted=True;updates=0
    while candid:
        s=candid.popleft();i=len(state);state.append(s)
        for k,r in fields(s):
            contacts.setdefault(k,(i,r))
        for I,W,l in neighbors(s):
            R=reduce([t for j,t in enumerate(s)if j not in I]+list(W))
            updates+=1
            if len(R)<len(s):
                assert exact(R)==exact(start)
                good=(l,sorted(R));break
            r=tuple(sorted(R))
            if r in seen:continue
            if len(seen)>=maxnodes:
                exhausted=False;continue
            seen.add(r);candid.append(r)
        if good:break
    return dict(start=start,part=part,states=state,contacts=contacts,updates=updates,done=exhausted,winning=good)

def outer_search(opt):
    T=load_all()[0];assert exact(T)==target
    part=json.loads(Path('binary312_A255_move_components.json').read_bytes())['components']
    Y=[];store=[];wins=[]
    for C in part:
        q=run([T[i]for i in C],C,opt.cap)
        Y.append(q)
        if len(C)>1:print('part',C,'states',len(q['states']),'done',q['done'],'contacts',len(q['contacts']),'winning',bool(q['winning']),flush=True)
        if q['winning']:
            L,U=q['winning'];r=reduce([t for j,t in enumerate(T)if j not in C]+U)
            assert len(r)<313 and exact(r)==target
            wins.append(dict(source=C,move=L,binary=sorted(r)))
    avail=defaultdict(list)
    for i,x in enumerate(Y):
        for k,(z,r) in x['contacts'].items():avail[k].append((i,z,r))
    seen=set();cross=[]
    for (kind,h,w),P in sorted(avail.items()):
        if kind!='closed':continue
        for a,b in combinations(P,2):
            if a[0]==b[0]:continue
            key=('pair',a[0],b[0],h,w)
            if key not in seen:
                seen.add(key);cross.append((key,a,b))
        for a,b in product(avail.get(('open',h,w),[]),P):
            if a[0]==b[0]:continue
            key=('triple',a[0],b[0],h,w)
            if key not in seen:
                seen.add(key);cross.append((key,a,b))
    for k,a,b in cross:
       p,q=Y[a[0]],Y[b[0]]
       C=p['part']+q['part'];R=list(p['states'][a[1]])+list(q['states'][b[1]])
       assert exact(R)==exact([T[i]for i in C])
       store.append(dict(kind=k[0],components=[p['part'],q['part']],mode=k[3],direction=k[4],witness_blocks=[p['states'][a[1]],q['states'][b[1]]],positions=[a[2],b[2]],factors=R))
    print('contacts',len(cross),'among pairs',len({tuple(sorted(x[0][1:3]))for x in cross}),'direct_wins',len(wins),flush=True)
    opt.output.write_text(json.dumps(dict(components=[dict(slots=q['part'],count=len(q['states']),done=q['done'],moves=q['updates'],menu=len(q['contacts']))for q in Y],cross=store,binary_wins=wins),indent=2))
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('output',type=Path);P.add_argument('--cap',type=int,default=30000)
    outer_search(P.parse_args())
