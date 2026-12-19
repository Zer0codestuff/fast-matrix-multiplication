"""Quartic extension of the exact factorized F2 dyad-move orbit."""
from binary312_A255_exact_flip_component_orbits import *
from binary312_A255_exact_flip_factorized_orbit import merge,axes_deps
from binary312_pair_dep import pair
from binary312_patch_relations import decode
from math import prod
from functools import lru_cache

@lru_cache(maxsize=400000)
def quad_menu(F,h):
    D0=D[(h+2)%3];z=0
    for t in F:z^=pair(t,h)
    if not z:return (0,0)
    return decode(z,D0)

def quad_moves(S):
    for I in combinations(range(len(S)),4):
        T=tuple(S[j]for j in I)
        for h in range(3):
            a,b=(h+1)%3,(h+2)%3
            # A common paired axis can be transformed by ordinary GL4 rebasing.
            na=len({t[a]for t in T});nb=len({t[b]for t in T})
            if min(na,nb)==1 or (na==4 and nb==4):continue
            R=quad_menu(T,h)
            if R is None:continue
            for g in range(4):
                Z=[list(t)for t in T];Z[g][a],Z[g][b]=R
                for j in range(4):
                    if j!=g:Z[j][h]^=T[g][h]
                yield I,tuple(map(tuple,Z)),('quartic',h,I,g)

def open_quads(S):
    G=defaultdict(list)
    for i,t in enumerate(S):
        for h in range(3):G[h,t[h]].append(i)
    for (h,p),L in G.items():
        if len(L)<2:continue
        for g in range(3):
            if g==h:continue
            for i,j in combinations(L,2):
                v=S[i][g]^S[j][g]
                if not v:continue
                yield ('p2',h,g,v),(p,(i,j))
                for k in G.get((g,v),()):
                    w=S[k][h]^p
                    if w:yield ('hinge',h,w),(h,g,(i,j,k))
            for I in combinations(L,3):
                v=0
                for j in I:v^=S[j][g]
                if v:yield ('p3',g,v),(h,g,I)

def evaluate(T,part,maxnodes,old=None):
    S=tuple(sorted(T))
    roots=[S] if old is None else list(dict.fromkeys(old))
    queue=deque(roots);seen=set(roots);state=[];contacts={};done=True;win=None;updates=0
    while queue:
        s=queue.popleft();i=len(state);state.append(s)
        for k,r in chain(fields(s),open_quads(s)):
            # p2 remembers multiple distinct h directions if needed for proof,
            # although cross components' equality menus forbid identical ones.
            contacts.setdefault(k,(i,r))
        for I,W,l in chain(neighbors(s),quad_moves(s)):
            E=[t for j,t in enumerate(s)if j not in I]+list(W)
            R=tuple(sorted(reduce(E)))
            updates+=1
            if len(R)<len(s):
                assert exact(R)==exact(S)
                win=(l,R);break
            if R in seen:continue
            if len(seen)>=maxnodes:
                done=False;continue
            seen.add(R);queue.append(R)
        if win:break
    return dict(part=part,states=state,contacts=contacts,done=done,winning=win,updates=updates)

def crossed(Y):
    avail=defaultdict(list);S=set();ed=[]
    for i,q in enumerate(Y):
        for k,(g,r) in q['contacts'].items():avail[k].append((i,g,r))
    def add(a,b,label):
        if a[0]==b[0]:return
        t=tuple(sorted((a[0],b[0])))
        if t in S:return
        S.add(t);ed.append((*t,label))
    for (k,*X),P in sorted(avail.items()):
        if k!='closed':continue
        for a,b in combinations(P,2):add(a,b,('pair',X,a,b))
        for a,b in product(avail.get(('open',*X),()),P):add(a,b,('triple',X,a,b))
    if ed:return ed
    for (k,*X),P in sorted(avail.items()):
        if k=='p2':
            for a,b in combinations(P,2):
                if a[0]==b[0]:continue
                assert a[2][0]!=b[2][0]
                add(a,b,('quartic22',X,a,b))
        elif k in ('hinge','p3'):
            for a,b in product(P,avail.get(('closed',*X),())):
                add(a,b,('quartic31',X,a,b))
    return ed

def work(opt):
    T=load_all()[0];assert exact(T)==target
    Q=json.loads(Path(opt.input).read_bytes());parts=[s['part']for s in Q]
    cache={tuple(sorted(s['part'])):s['states']for s in Q};done={};hist=[]
    for depth in range(opt.rounds):
        Y=[]
        for part in parts:
            k=tuple(sorted(part))
            if k not in done:done[k]=evaluate([T[i]for i in part],part,opt.cap,cache.get(k))
            y=done[k];Y.append(y)
            if y['winning']:
                L,R=y['winning'];U=reduce([t for i,t in enumerate(T)if i not in part]+list(R))
                assert len(U)<313 and exact(U)==target
                print('WIN',part,L,len(U),flush=True)
                opt.output.write_text(json.dumps(dict(winning=sorted(U),part=part,move=L),indent=2));return
        cross=crossed(Y)
        print('step',depth,'n',len(parts),'states',sum(len(y['states'])for y in Y),'cross',len(cross),'labels',Counter(x[2][0]for x in cross),'complete',all(y['done']for y in Y),flush=True)
        for i,j,k in cross:print('contact',parts[i],parts[j],k,flush=True)
        hist.append(dict(components=parts,cross=cross,complete=all(y['done']for y in Y),states=sum(len(y['states'])for y in Y)))
        if not cross:
            opt.output.write_text(json.dumps(dict(hist=hist,state_product=prod(len(q['states'])for q in Y),pair_spans=axes_deps(Y)),indent=2))
            opt.output.with_name(opt.output.stem+'_all_states.json').write_text(json.dumps([{k:q[k]for k in ('part','states')}for q in Y],separators=(',',':')))
            return
        parts=merge(parts,cross)
    raise RuntimeError('did not finish')
if __name__=='__main__':
    from itertools import chain
    P=argparse.ArgumentParser();P.add_argument('input',type=Path);P.add_argument('output',type=Path);P.add_argument('--cap',type=int,default=30000);P.add_argument('--rounds',type=int,default=8)
    work(P.parse_args())
