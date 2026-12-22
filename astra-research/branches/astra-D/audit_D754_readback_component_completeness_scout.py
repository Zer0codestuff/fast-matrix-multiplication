from itertools import product,combinations
from collections import defaultdict, Counter
import json

D=3
def atom(a,b,c):
    return sum(1 << (i*D*D+j*D+k)
               for i,j,k in product(range(D),repeat=3)
               if (a>>i)&(b>>j)&(c>>k)&1)
def bit(i,j,k):return 1<<(i*9+j*3+k)
def components(adj):
    todo=set(adj); result=[]
    while todo:
        i=todo.pop(); D={i};w=[i]
        while w:
            others=adj[w.pop()]-D;D|=others;todo-=others;w.extend(others)
        result.append(D)
    return result
atom2f={atom(*p):p for p in product(range(1,8),repeat=3)}
pairs=defaultdict(list)
for u,v in combinations(atom2f,2):pairs[u^v].append((u,v))
def lists(T,r):
    if r==3:
        return sorted({tuple(sorted((u,v,w))) for u in atom2f
                       for v,w in pairs.get(T^u,()) if u!=v and u!=w})
    assert r==4
    return sorted({tuple(sorted((u,v,w,z))) for b,P in pairs.items()
                for u,v in P for w,z in pairs.get(T^b,()) if len({u,v,w,z})==4})
def run(R,stars,fixed,T0):
    mv=[(0,i,j) for i in range(R,3) for j in range(R)]
    mv += [(1,i,j) for i in range(R) for j in range(R,3)]
    def matrix(a,b):
        W={(i,j):int(i==j) for i in range(R) for j in range(R)}
        XY=fixed.copy();XY.update(dict(zip(stars,(a,b))))
        for (_,i,j),val in XY.items():W[i,j]=val
        tail=[(i,j,(sum(W[i,k]*W[k,j] for k in range(R))&1))
              for i,j in product(range(R,3),repeat=2)]
        for i,j,txt in tail:W[i,j]=txt
        return W,tuple(t for _,_,t in tail)
    if R==1:
        lower=3
    else:
        lower=4
    sol_code=[]
    for a,b in product(range(2),repeat=2):
        W,Tail=matrix(a,b)
        if Tail==T0:sol_code.append((a,b))
    assert sol_code
    def key(a,b):
        X,Y=[],[]
        for z in mv:
            v=(dict(zip(stars,(a,b)))|fixed)[z]
            (X if z[0]==0 else Y).append(v)
        return tuple(X),tuple(Y)
    ci={c:key(*c) for c in sol_code}
    cm=components({c:{f for f in sol_code if ci[f][0]==ci[c][0] or ci[f][1]==ci[c][1]}
                   for c in sol_code})
    readcomp={a:i for i,S in enumerate(cm) for a in S}
    W,Tail=matrix(*sol_code[0]); include=W.copy()
    for t,i,j in stars:include[i,j]=0
    target=sum(bit(i,j,0) for (i,j),v in include.items() if v)
    target|=sum(bit(i,j,k+1) for k,(t,i,j) in enumerate(stars))
    S=lists(target,lower)
    assert S
    adj={i:set() for i in range(len(S))}
    retained=defaultdict(list)
    for i,ss in enumerate(S):
        for P in combinations(ss,lower-2):retained[P].append(i)
    for L in retained.values():
        for i,j in combinations(L,2):
            adj[i].add(j);adj[j].add(i)
    cf=components(adj)
    def ri(ss):
        Cs=[atom2f[u][2] for u in ss]
        possible=[]
        for a,b in sol_code:
            ell=1|(a<<1)|(b<<2)
            if sum(((ell&v).bit_count()&1)==0 for v in Cs)==2:
                # The exact I_R anchor forces the two killed star columns independent
                # only if their tails are independent; test explicitly.
                dead=[v>>1 for v in Cs if ((ell&v).bit_count()&1)==0]
                if all(dead) and dead[0]!=dead[1]:
                    possible.append(readcomp[(a,b)])
        assert possible
        return tuple(sorted(set(possible)))
    bycomp=Counter()
    for C in cf:
        g={ri(S[j]) for j in C}
        assert len(g)==1,(R,stars,fixed,T0)
        bycomp[next(iter(g))]+=1
    return {'rank':lower,'formulas':len(S),'cc':len(cf),
            'component_set_multiplicities':{str(k):v for k,v in bycomp.items()},
            'stars':stars,'fixed':[(k,v) for k,v in fixed.items()],'tail':T0,
            'collision':any(v>1 for v in bycomp.values())}
sols=[]
for R in (1,2):
    mv=[(0,i,j) for i in range(R,3) for j in range(R)]
    mv += [(1,i,j) for i in range(R) for j in range(R,3)]
    for stars in combinations(mv,2):
      rest=[x for x in mv if x not in stars]
      for vals in product(range(2),repeat=len(rest)):
        fixed=dict(zip(rest,vals))
        tails=set()
        for a,b in product(range(2),repeat=2):
            XY=fixed.copy();XY.update(dict(zip(stars,(a,b))))
            tails.add(tuple((sum(XY[0,i,k]*XY[1,k,j] for k in range(R))&1)
                           for i,j in product(range(R,3),repeat=2)))
        sols.extend(run(R,stars,fixed,T) for T in tails)
print(json.dumps({'fixtures':len(sols),'invariant_verified':True,
                  'complete_in_small_fixtures':not any(s['collision'] for s in sols),
                  'samples':[s for s in sols if s['collision']][:4]},indent=2))
