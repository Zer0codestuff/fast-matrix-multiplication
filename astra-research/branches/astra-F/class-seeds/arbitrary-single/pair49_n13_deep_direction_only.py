#!/usr/bin/env python3
"""Try to exclude rank 12 on finite direction sets without tensor equations."""
from local_koszul_bounds import *
from itertools import permutations
sys.path.insert(0,str(P))
from residual_sat import CNF
from pysat.solvers import Cadical195

def exclusions(F,args):
    E=F['allowed'];r=12;N=CNF();X=[{u:N.new() for u in row} for row in E]
    C=Counter()
    for M in X:
        V=list(M.values());N.add(N.tally(V,r));N.add(N.NEG(N.tally(V,r+1)))
    G=defaultdict(set)
    for a,b,u,v in F['forbidden']:
        N.add(-X[a][u],-X[b][v]);C['forbid']+=1
    for a,b,u,v in F['forced']:
        x,y=X[a][u],X[b][v]
        G[a,x,b].add(y);G[b,y,a].add(x);C['force_edge']+=1
    for (a,x,b),L in G.items():
        for u,v in combinations(L,2):
            N.add(-x,-u,-v);C['two_neighbors_one_mode']+=1
    K=set()
    for a,b,c in permutations(range(3)):
      for x in X[a].values():
       for y in G.get((a,x,b),()):
        for z in G.get((b,y,c),()):
         for w in G.get((c,z,a),()):
            if x!=w:K.add(tuple(sorted((x,y,z,w))))
    for t in sorted(K):N.add(*[-x for x in t]);C['chain']+=1
    fn=H/f'pair49_n13_deep_dironly_{args.id}{args.tag}'
    fn.with_suffix('.cnf').write_text(f'p cnf {N.n} {len(N.clauses)}'+chr(10)+chr(10).join(' '.join(map(str,c+[0])) for c in N.clauses)+chr(10))
    print('encoding',N.n,len(N.clauses),dict(C),flush=True)
    s=Cadical195(bootstrap_with=N.clauses,with_proof=True);ans=s.solve()
    if not ans:
        fn.with_suffix('.drat').write_text(chr(10).join(s.get_proof())+chr(10))
    else:
        sol={x for x in s.get_model() if x>0}
        V=[sorted(u for u,i in M.items() if i in sol) for M in X]
        assert all(len(t)==r for t in V)
        fn.with_suffix('.candidate_labels.json').write_text(json.dumps(V,separators=(',',':'))+chr(10))
    print('SAT',ans,flush=True)
    return ans

def main(args):
    F=json.loads((H/args.bounds).read_text())['types']
    d=F[args.id];T=d['terms'];R=d['rank_type'];cert=d['certificate'];r=12
    assert cert['lower']==r and not d['proved_no_binary']
    A=[None]*3
    for m,c,distinct,W in cert['substitution']:
        if not distinct:continue
        assert len(W)==(1<<R[m])-1
        assert all(b[0]>=r-1 for b in W.values())
        A[m]={int(u) for u,b in W.items() if b[0]<r}
    assert all(A)
    for m,u,v,q in cert['distinct_cuts']:
        assert q[0]>=r
        A[m]-={u,v,u^v}
    allowed=tuple(tuple(sorted(x)) for x in A)
    old=H/f'pair49_n13_deep_atoms_pair_cuts_{args.id}.json'
    if old.exists():
        L=json.loads(old.read_text())
        if tuple(map(tuple,L['allowed']))==allowed:
            return exclusions(L,args)
    E={'allowed':allowed,'forced':[],'forbidden':[],'ranks':[]}
    for a,b in sorted(combinations(range(3),2),key=lambda q:len(A[q[0]])*len(A[q[1]])):
        c=Counter()
        for u in allowed[a]:
            U,R0=projected(T,R,a,[u])
            for v in allowed[b]:
                V,R1=projected(U,R0,b,[v]);h=threshold_bound(V,R1,r-1,a)
                c[h[0]]+=1
                if h[0]>=r:
                    E['forbidden'].append((a,b,u,v));E['ranks'].append((a,b,u,v,h))
                elif h[0]>=r-1:
                    E['forced'].append((a,b,u,v));E['ranks'].append((a,b,u,v,h))
        (H/f'pair49_n13_deep_dironly_{args.id}{args.tag}_paircuts.json').write_text(json.dumps(E,separators=(',',':'))+chr(10))
        print('pair',a,b,dict(c),flush=True)
        if not exclusions(E,args):return

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('id',type=int);a.add_argument('--bounds',default='pair49_n13_deep_prepass_bounded.json');a.add_argument('--tag',default='');main(a.parse_args())
