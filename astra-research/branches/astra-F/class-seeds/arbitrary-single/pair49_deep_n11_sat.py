#!/usr/bin/env python3
"""Exact XOR-SAT on the deepest eleven-removal gadget (6×6×6)."""
from pair49_shrink import *
sys.path.insert(0,str(P))
from residual_sat import CNF
from itertools import product,combinations

def main(args):
    F=json.loads((H/'pair49_deep_removals_classified_n11.json').read_text())
    idx=next(i for i,t in enumerate(F) if t['rank_type']==[6,6,6])
    U=F[idx];S=U['terms'];R=tuple(U['rank_type']);r=args.rank
    target=xor_words(rank1(*x,R) for x in S)
    C=CNF(native=True);X=[[[C.new() for k in range(6)] for m in range(3)] for i in range(r)]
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
    for i in range(r-1):
        a,b=[sum(t,[]) for t in X[i:i+2]];eq=True
        for x,y in zip(reversed(a),reversed(b)):
            C.add(C.NEG(eq),C.NEG(x),y);eq=C.AND(eq,C.NEG(C.XOR(x,y)))
        C.add(C.NEG(eq))
    for i,j in combinations(range(r),2):
        E=[equal(X[i][m],X[j][m]) for m in range(3)]
        for a,b in combinations(E,2):C.add(C.NEG(a),C.NEG(b))
    if args.substitution:
        S0=json.loads((H/'pair49_deep_n11_substitution_koszul.json').read_text())
        assert S0['type']==idx and r==10
        E=[]
        for m,D0 in enumerate(S0['modes']):
            allowed=D0['bad_directions']
            assert all(v>=49 for v in D0['rank_by_direction'].values())
            g=[]
            for i,t in enumerate(X):
                one={}
                for u in allowed:
                    sel=True
                    for j,v in enumerate(t[m]):sel=C.AND(sel,v if u>>j&1 else C.NEG(v))
                    one[u]=sel
                C.add(*one.values())
                g.append(one)
            E.append(g)
            for i,j in combinations(range(r),2):
                for u in allowed:C.add(C.NEG(g[i][u]),C.NEG(g[j][u]))
        for a,b,u,v in S0['forced_coincidence']:
            for i,j in product(range(r),repeat=2):
                if i!=j:C.add(C.NEG(E[a][i][u]),C.NEG(E[b][j][v]))
    for i,j,k in product(range(6),repeat=3):
        C.assert_parity([C.AND(C.AND(t[0][i],t[1][j]),t[2][k]) for t in X],bool((target>>((i*6+j)*6+k))&1))
    stats=Counter()
    for m in range(3):
        a,b=(m+1)%3,(m+2)%3
        act={};ranks={}
        for u in range(1,64):
            V=[0]*6
            for t in S:
                if ((t[m]&u).bit_count()%2):
                    for k in bits(t[a]):V[k]^=t[b]
            G0=[sum(((x>>j)&1)<<i for i,x in enumerate(V)) for j in range(6)]
            rk=len(system_cols(V));ranks[u]=rk;act[u]=[linear(t[m],u) for t in X]
            C.add(C.tally(act[u],rk))
            if args.strong:
                ore=C.tally(act[u],rk+1)
                for side,F0 in ((a,G0),(b,V)):
                    R0=list(system_cols([s for s in range(1,64) if all((t&s).bit_count()%2==0 for t in F0)]).values())
                    for i,t in enumerate(X):
                        for u0 in R0:C.add(ore,C.NEG(act[u][i]),C.NEG(linear(t[side],u0)))
            stats['slice']+=1
        Y=[]
        for u,v in combinations(range(1,64),2):
            w=u^v
            if w<=v:continue
            k=(ranks[u]+ranks[v]+ranks[w]+1)//2
            if k<args.min_cut:continue
            Y.append((-k,u,v,w))
        for t in sorted(Y)[:args.flats]:
            mk,u,v,w=t
            active=[C.OR(x,y) for x,y in zip(act[u],act[v])]
            C.add(C.tally(active,-mk));stats['line']+=1
    D=H/f'pair49_deep_n11_sat_r{r}_s{int(args.strong)}_f{args.flats}_sub{int(args.substitution)}'
    L=[' '.join(map(str,row+[0])) for row in C.clauses]+['x'+' '.join(map(str,([R[0] if b else -R[0]]+R[1:]+[0]))) for R,b in C.xors]
    f=D.with_suffix('.xcnf');f.write_text(f'p cnf {C.n} {len(L)}'+chr(10)+chr(10).join(L)+chr(10))
    print('encoding',r,C.n,len(C.clauses),len(C.xors),stats,flush=True)
    bs=[p for p in (H.parent.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()]
    assert len(bs)==1
    try:
        p=subprocess.run([str(bs[0]),'--verb=0','--threads=1','--maxtime='+str(args.seconds),str(f)],capture_output=True,text=True,timeout=args.seconds+65)
        f0=p.stdout+p.stderr
    except subprocess.TimeoutExpired as e:
        f0=(e.stdout or b'').decode() if not isinstance(e.stdout,str) else e.stdout
    D.with_suffix('.solver.log').write_text(f0)
    ans=True if 's SATISFIABLE' in f0 else False if 's UNSATISFIABLE' in f0 else None
    sol=None
    if ans:
        V={int(x) for l in f0.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
        sol=[tuple(sum((1<<j) for j,v in enumerate(t) if v in V) for t in T) for T in X]
        assert all(all(x) for x in sol) and xor_words(rank1(*x,R) for x in sol)==target
    D.with_suffix('.json').write_text(json.dumps({'rank':r,'type':idx,'result':ans,'terms_mod2':sol},separators=(',',':'))+chr(10))
    print('result',ans,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--rank',type=int,default=10);p.add_argument('--seconds',type=int,default=180)
    p.add_argument('--substitution',action='store_true');p.add_argument('--strong',action='store_true');p.add_argument('--flats',type=int,default=100);p.add_argument('--min-cut',type=int,default=8)
    main(p.parse_args())
