#!/usr/bin/env python3
"""Prove or narrow the one unpeeled 7×7×7 DPS201 12-removal type."""
from local_koszul_bounds import *
from itertools import permutations
sys.path.insert(0,str(P))
from residual_sat import CNF
from pysat.solvers import Cadical195

def system(args):
    F=json.loads((H/'pair49_deep_n12_deepest_general_koszul.json').read_text())
    T=F['terms'];R=[7]*3;r=11
    E=[[u for u,x in U if x[0]==r-1] for m,_,U in F['one_direction']]
    assert all(len(U)==15 for U in E) and F['baseline'][0][0]==r
    assert all(all(x[0]>=r-1 for _,x in U) for m,_,U in F['one_direction'])
    assert all([x for x,D0 in row if D0[0]<r]==d for d,(_,_,row) in zip(E,F['one_direction']))
    res={'type':F['type'],'r':r,'labels':E,'pairs':[],'subspaces':[]}
    fname=H/'pair49_n12_deepest_direction_bounds.json'
    if fname.exists():
        res=json.loads(fname.read_text())
        assert res['labels']==E
    if not res['pairs']:
      for a,b in combinations(range(3),2):
        Q=Counter()
        for u,v in product(E[a],E[b]):
            T1,R1=projected(T,R,a,[u]);T2,R2=projected(T1,R1,b,[v])
            D=rank_bounds(T2,R2)[0]
            Q[D[0]]+=1
            if D[0]>=r-1:res['pairs'].append((a,b,u,v,D))
        print('pairs',a,b,dict(Q),flush=True)
      fname.write_text(json.dumps(res,separators=(',',':'))+chr(10))
    if args.subspaces and not res['subspaces']:
      for m in range(3):
        F0={}
        W=sum(1<<j for j in E[m]);see=set();ct=Counter()
        for s in range(2,args.subspaces+1):
          for G in combinations(E[m],s):
            B=system_cols(G)
            if len(B)!=s:continue
            J={0}
            for x in B.values():J|={x^y for y in J}
            w=sum(1<<j for j in J);k=w&W
            if w in see:continue
            see.add(w)
            P1,R1=projected(T,R,m,J);D=rank_bounds(P1,R1)[0]
            if r-D[0]>=k.bit_count():continue
            old=F0.get(k)
            if old is None or old[1][0]<D[0]:F0[k]=(w,D)
            ct[D[0]]+=1
          print('subspaces',m,s,len(see),len(F0),dict(ct),flush=True)
        for k,(w,D) in sorted(F0.items()):res['subspaces'].append((m,k,w,D))
      fname.write_text(json.dumps(res,separators=(',',':'))+chr(10))
    return res

def model(F,args):
    E=F['labels'];r=F['r'];N=CNF();X=[{u:N.new() for u in row} for row in E]
    C=Counter()
    for M in X:
        V=list(M.values());N.add(N.tally(V,r));N.add(N.NEG(N.tally(V,r+1)))
    for m,w,U,D in F['subspaces']:
        V=[X[m][u] for u in bits(w)];N.add(N.NEG(N.tally(V,r-D[0]+1)));C['subspace']+=1
    G=defaultdict(set)
    for a,b,u,v,D in F['pairs']:
        x,y=X[a][u],X[b][v]
        if D[0]>=r:
            N.add(-x,-y);C['forbid']+=1
        else:
            assert D[0]==r-1
            G[a,x,b].add(y);G[b,y,a].add(x);C['force']+=1
    for (a,x,b),L in G.items():
        for u,v in combinations(L,2):
            N.add(-x,-u,-v);C['two_neighbors_one_mode']+=1
    D=set()
    for a,b,c in permutations(range(3)):
      for x in X[a].values():
       for y in G.get((a,x,b),()):
        for z in G.get((b,y,c),()):
         for w in G.get((c,z,a),()):
            if x!=w:D.add(tuple(sorted((x,y,z,w))))
    for t in sorted(D):N.add(*[-x for x in t]);C['chain']+=1
    f=H/f'pair49_n12_deepest_direction_s{args.subspaces}'
    assert N.n
    f.with_suffix('.cnf').write_text(f'p cnf {N.n} {len(N.clauses)}'+chr(10)+chr(10).join(' '.join(map(str,c+[0])) for c in N.clauses)+chr(10))
    print('encoding',N.n,len(N.clauses),dict(C),flush=True)
    s=Cadical195(bootstrap_with=N.clauses,with_proof=True);ans=s.solve()
    if not ans:
        f.with_suffix('.drat').write_text(chr(10).join(s.get_proof())+chr(10))
    else:
        sol={x for x in s.get_model() if x>0}
        V=[sorted(u for u,i in M.items() if i in sol) for M in X]
        assert all(len(t)==r for t in V)
        f.with_suffix('.candidate_labels.json').write_text(json.dumps(V,separators=(',',':'))+chr(10))
    print('SAT',ans,flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--subspaces',type=int,default=3)
    args=a.parse_args();model(system(args),args)
