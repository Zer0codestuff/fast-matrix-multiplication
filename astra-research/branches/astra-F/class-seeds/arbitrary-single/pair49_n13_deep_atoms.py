#!/usr/bin/env python3
"""Sparse linear-parity selector on finite Koszul-admissible atoms (no CP gates)."""
from local_koszul_bounds import *
from itertools import product,combinations
sys.path.insert(0,str(P))
from residual_sat import CNF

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
    assert all(A), 'This model assumes all modes admit only distinct eligible directions'
    for m,u,v,q in cert['distinct_cuts']:
        assert q[0]>=r
        A[m]-={u,v,u^v}
    allowed=tuple(tuple(sorted(x)) for x in A)
    out=H/f'pair49_n13_deep_atoms_{args.id}_p{int(args.pairs)}'
    G=[];bad=set()
    cache=H/f'pair49_n13_deep_atoms_pair_cuts_{args.id}.json'
    if args.pairs:
      if cache.exists():
        L=json.loads(cache.read_text())
        assert tuple(map(tuple,L['allowed']))==allowed
        G=[tuple(t) for t in L['forced']];bad={tuple(t) for t in L['forbidden']}
      else:
        for a,b in combinations(range(3),2):
          ctr=Counter()
          for u in allowed[a]:
            U,R0=projected(T,R,a,[u])
            for v in allowed[b]:
                V,R1=projected(U,R0,b,[v]);h=rank_bounds(V,R1)[0][0]
                ctr[h]+=1
                if h==r-1:G.append((a,b,u,v))
                elif h>=r:bad.add((a,b,u,v))
          print('pair',a,b,dict(ctr),flush=True)
        cache.write_text(json.dumps({'allowed':allowed,'forced':G,'forbidden':sorted(bad)},separators=(',',':'))+chr(10))
    if args.pairs:
      for a,b,u,v in G:
        assert (a,b,u,v) not in bad
    C=CNF(native=True);X={};Y=[defaultdict(list) for _ in range(3)]
    y=[{u:C.new() for u in row} for row in allowed]
    M=[[] for _ in range(R[0]*R[1]*R[2])]
    for t in product(*allowed):
        if any((a,b,t[a],t[b]) in bad for a,b in combinations(range(3),2)):continue
        v=C.new();X[t]=v
        for m,u in enumerate(t):Y[m][u].append(v)
        for k in bits(rank1(*t,R)):M[k].append(v)
    # Equivalent label indicators, each used by at most one selected atom.
    for m,W in enumerate(Y):
      for u,ind in y[m].items():
        V=W[u]
        C.add(-ind,*V)
        previous=False
        for x in V:
            C.add(-x,ind);C.add(-x,C.NEG(previous))
            previous=C.OR(previous,x)
    V=list(y[min(range(3),key=lambda m:len(y[m]))].values())
    C.add(C.tally(V,r));C.add(C.NEG(C.tally(V,r+1)))
    for a,b,u,v in bad:C.add(-y[a][u],-y[b][v])
    if G:
        XY=defaultdict(list)
        for t,z in X.items():
            for a,b in combinations(range(3),2):XY[a,b,t[a],t[b]].append(z)
        for a,b,u,v in G:C.add(-y[a][u],-y[b][v],*XY[a,b,u,v])
    target=xor_words(rank1(*t,R) for t in T)
    for k,W in enumerate(M):C.assert_parity(W,bool(target>>k&1))
    stats=Counter()
    for m,s in enumerate(R):
      a,b=(m+1)%3,(m+2)%3
      for u in range(1,1<<s):
        v=[0]*R[a]
        for t in T:
            if (t[m]&u).bit_count()%2:
                for k in bits(t[a]):v[k]^=t[b]
        rank=len(system_cols(v))
        C.add(C.tally([x for k,x in y[m].items() if (k&u).bit_count()%2],rank))
        stats['slices']+=1
    print('encoding',R,list(map(len,allowed)),len(X),C.n,len(C.clauses),len(C.xors),'pairs',len(G),len(bad),flush=True)
    L=[' '.join(map(str,row+[0])) for row in C.clauses]+['x'+' '.join(map(str,([R[0] if b else -R[0]]+R[1:]+[0]))) for R,b in C.xors]
    f=out.with_suffix('.xcnf');f.write_text(f'p cnf {C.n} {len(L)}'+chr(10)+chr(10).join(L)+chr(10))
    bs=[p for p in (H.parent.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()]
    assert len(bs)==1
    try:
        g=subprocess.run([str(bs[0]),'--verb=0','--threads=1','--maxtime='+str(args.seconds),str(f)],encoding='utf-8',capture_output=True,timeout=args.seconds+20)
        R0=g.stdout+g.stderr
    except subprocess.TimeoutExpired as e:
        R0=(e.stdout or b'').decode() if not isinstance(e.stdout,str) else e.stdout
    out.with_suffix('.solver.log').write_text(R0)
    ans=True if 's SATISFIABLE' in R0 else False if 's UNSATISFIABLE' in R0 else None
    sol=None
    if ans:
        V={int(x) for l in R0.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
        sol=[x for x,v in X.items() if v in V];assert len(sol)==r
        assert all(len({x[m] for x in sol})==r for m in range(3))
        assert xor_words(rank1(*x,R) for x in sol)==target
    result={'deep_type':args.id,'old_masks':d['masks'],'result':ans,'terms_mod2':sol}
    out.with_suffix('.json').write_text(json.dumps(result,separators=(',',':'))+chr(10))
    print('result',args.id,ans,flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('id',type=int);a.add_argument('--bounds',default='pair49_n13_deep_prepass_bounded.json');a.add_argument('--pairs',action='store_true');a.add_argument('--seconds',type=int,default=300)
    main(a.parse_args())
