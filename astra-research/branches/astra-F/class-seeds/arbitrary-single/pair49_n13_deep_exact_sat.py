#!/usr/bin/env python3
"""Rank-12 exact CP SAT in the low-marginal DPS201 thirteen-removal gadgets."""
from local_koszul_bounds import *
from itertools import product,combinations
sys.path.insert(0,str(P))
from residual_sat import CNF

def encode(d,args):
    T=d['terms'];R=d['rank_type'];r=getattr(args,'rank',12)
    if not getattr(args,'disjoint',False):
        assert d['certificate']['lower']==r, 'This mode assumes target rank already bounded below'
    C=CNF(native=not getattr(args,'plain_cnf',False));X=[[[C.new() for k in range(s)] for s in R] for _ in range(r)]
    def linear(L,u):
        q=False
        for k in bits(u):q=C.XOR(q,L[k])
        return q
    def equal(A,B):
        b=True
        for x,y in zip(A,B):b=C.AND(b,C.NEG(C.XOR(x,y)))
        return b
    for t in X:
        for v in t:C.add(*v)
        if getattr(args,'disjoint',False):
            for old in T:C.add(*[(-v if u>>i&1 else v) for u,axis in zip(old,t) for i,v in enumerate(axis)])
    for i in range(r-1):
        a,b=[sum(t,[]) for t in X[i:i+2]];eq=True
        for x,y in zip(reversed(a),reversed(b)):
            C.add(C.NEG(eq),C.NEG(x),y);eq=C.AND(eq,C.NEG(C.XOR(x,y)))
        C.add(C.NEG(eq))
    for i,j in combinations(range(r),2):
        E=[equal(X[i][m],X[j][m]) for m in range(3)]
        for a,b in combinations(E,2):C.add(C.NEG(a),C.NEG(b))
    D={m:{int(u):h for u,h in L.items()} for m,a,rep,L in d.get('certificate',{}).get('substitution',[])}
    V={m:{a^b,a,b} for m,a,b,k in d.get('certificate',{}).get('distinct_cuts',[])}
    for m,a,b,u in d.get('certificate',{}).get('distinct_cuts',[]):V.setdefault(m,set()).update((a,b,a^b))
    for m,L in d.get('certificate',{}).get('banned_directions',{}).items():V.setdefault(int(m),set()).update(L)
    special_caps={int(m):set(V0) for m,V0 in d.get('certificate',{}).get('forced_cap1',{}).items()}
    plane_pairs={int(m):Q for m,Q in d.get('certificate',{}).get('same_mode_forbidden_pairs',{}).items()}
    allowed=[];labels=[]
    for m,s in enumerate(R):
      G=D.get(m,{})
      A=[u for u in range(1,1<<s) if (u not in G or G[u][0]<r) and u not in V.get(m,set())]
      allowed.append(A);F=[];labels.append(F)
      distinct=len(G)==(1<<s)-1 and all(g[0]>=r-1 for g in G.values())
      if len(A)==(1<<s)-1 and not plane_pairs.get(m) and not special_caps.get(m):
        if distinct:
            for i,j in combinations(range(r),2):C.add(C.NEG(equal(X[i][m],X[j][m])))
        continue
      for t in X:
        Z={}
        for u in A:
            q=True
            for j,v in enumerate(t[m]):q=C.AND(q,v if u>>j&1 else C.NEG(v))
            Z[u]=q
        C.add(*Z.values());F.append(Z)
      if distinct:
        for i,j in combinations(range(r),2):
            for u in A:C.add(C.NEG(F[i][u]),C.NEG(F[j][u]))
      else:
        for u in A:
            cap=1 if u in special_caps.get(m,set()) else r-G.get(u,(0,))[0]
            if cap<r:
                C.add(C.tally([C.NEG(Z[u]) for Z in F],r-cap))
    active={}
    def acts(m,u):
        P=active.get((m,u))
        if P is None:
            P=False
            for z in labels[m]:P=C.OR(P,z[u])
            active[m,u]=P
        return P
    for m,Q in plane_pairs.items():
        for u,v in Q:
            if labels[m] and u in labels[m][0] and v in labels[m][0]:
                C.add(C.NEG(acts(m,u)),C.NEG(acts(m,v)))
    for a,b,u,v,ob in d.get('certificate',{}).get('pair_cuts',[]):
        if not labels[a] or not labels[b] or u not in labels[a][0] or v not in labels[b][0]:continue
        Pa,Pb=acts(a,u),acts(b,v)
        if ob[0]>=r:C.add(C.NEG(Pa),C.NEG(Pb))
        elif ob[0]==r-1:
            for i in range(r):
                C.add(C.NEG(labels[a][i][u]),C.NEG(Pb),labels[b][i][v])
                C.add(C.NEG(labels[b][i][v]),C.NEG(Pa),labels[a][i][u])
        else:raise AssertionError(ob)
    target=xor_words(rank1(*x,R) for x in T)
    for i,j,k in product(*(range(d) for d in R)):
        C.assert_parity([C.AND(C.AND(t[0][i],t[1][j]),t[2][k]) for t in X],bool((target>>((i*R[1]+j)*R[2]+k))&1))
    stats=Counter()
    for m,dim in enumerate(R):
        a,b=(m+1)%3,(m+2)%3
        act={};ranks={}
        for u in range(1,1<<dim):
            S=[0]*R[a]
            for t in T:
                if ((t[m]&u).bit_count()%2):
                    for k in bits(t[a]):S[k]^=t[b]
            G0=[sum(((x>>j)&1)<<i for i,x in enumerate(S)) for j in range(R[b])]
            rk=len(system_cols(S));ranks[u]=rk;act[u]=[linear(t[m],u) for t in X]
            C.add(C.tally(act[u],rk))
            if args.strong:
                ore=C.tally(act[u],rk+1)
                for side,F0 in ((a,G0),(b,S)):
                    O=list(system_cols([s for s in range(1,1<<R[side]) if all((t&s).bit_count()%2==0 for t in F0)]).values())
                    for i,t in enumerate(X):
                        for v in O:C.add(ore,C.NEG(act[u][i]),C.NEG(linear(t[side],v)))
            stats['slice']+=1
        Y=[]
        for u,v in combinations(range(1,1<<dim),2):
            w=u^v
            if w<=v:continue
            k=(ranks[u]+ranks[v]+ranks[w]+1)//2
            if k>=8:Y.append((-k,u,v,w))
        for mk,u,v,w in sorted(Y)[:100]:
            C.add(C.tally([C.OR(x,y) for x,y in zip(act[u],act[v])],-mk));stats['line']+=1
    print('encoding',R,C.n,len(C.clauses),len(C.xors),dict(stats),'directions',list(map(len,allowed)),flush=True)
    return C,X,target

def run(d,i,args):
    R=d['rank_type'];T=d['terms'];C,X,target=encode(d,args)
    root=getattr(args,'file_prefix',f'pair49_n{getattr(args,"radius",13)}_deep_exact')
    name=H/f'{root}_{i}_strong{int(args.strong)}{args.tag}'
    L=[' '.join(map(str,row+[0])) for row in C.clauses]+['x'+' '.join(map(str,([R[0] if b else -R[0]]+R[1:]+[0]))) for R,b in C.xors]
    f=name.with_suffix('.xcnf');f.write_text(f'p cnf {C.n} {len(L)}'+chr(10)+chr(10).join(L)+chr(10))
    bs=[p for p in (H.parent.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()]
    assert len(bs)==1
    try:
        g=subprocess.run([str(bs[0]),'--verb=0','--threads=1','--maxtime='+str(args.seconds),str(f)],encoding='utf-8',capture_output=True,timeout=args.seconds+20)
        R0=g.stdout+g.stderr
    except subprocess.TimeoutExpired as e:
        R0=(e.stdout or b'').decode() if not isinstance(e.stdout,str) else e.stdout
    name.with_suffix('.solver.log').write_text(R0)
    ans=True if 's SATISFIABLE' in R0 else False if 's UNSATISFIABLE' in R0 else None
    sol=None
    if ans:
        V={int(x) for l in R0.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
        sol=[tuple(sum((1<<j) for j,v in enumerate(t) if v in V) for t in w) for w in X]
        assert all(all(x) for x in sol) and xor_words(rank1(*x,R) for x in sol)==target
    result={'deep_type':i,'rank':len(X),'old_masks':d['masks'],'result':ans,'terms_mod2':sol}
    name.with_suffix('.json').write_text(json.dumps(result,separators=(',',':'))+chr(10))
    print('result',i,ans,flush=True)
    return result

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('types',type=int,nargs='+');a.add_argument('--rank',type=int,default=12);a.add_argument('--radius',type=int,default=13);a.add_argument('--tag',default='');a.add_argument('--bounds',default='pair49_n13_deep_prepass_bounded.json');a.add_argument('--strong',action='store_true');a.add_argument('--seconds',type=int,default=300)
    p=a.parse_args();F=json.loads((H/p.bounds).read_text())['types']
    for i in p.types:run(F[i],i,p)
