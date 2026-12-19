#!/usr/bin/env python3
"""Same-mode plane quotient cuts with an exact weighted-cardinality test."""
from pair49_n14_low_two_step import scan
from pair49_n13_deep_exact_sat import *
from pysat.solvers import Cadical195

def examine(d,args):
    T,R=d['terms'],d['rank_type'];q=d['certificate'];r=args.rank
    B=q['substitution'];S0={m:{int(u):r-z[0] for u,z in X.items() if z[0]<r} for m,_,_,X in B}
    C=CNF(native=False);A={m:{u:[C.new() for _ in range(k)] for u,k in Z.items()} for m,Z in S0.items()}
    for m,W in A.items():
        C.add(C.tally([x for X in W.values() for x in X],r))
        for X in W.values():
            for i,j in zip(X,X[1:]):C.add(-j,i)
        # Full concision: no nonzero linear functional kills every
        # active direction in a marginal.
        for f in range(1,1<<R[m]):
            C.add(*[X[0] for u,X in W.items() if (u&f).bit_count()%2])
        if args.slice_count:
            a,b=(m+1)%3,(m+2)%3
            candidates=[]
            for f in range(1,1<<R[m]):
                Q=[0]*R[a]
                for t in T:
                    if (f&t[m]).bit_count()%2:
                        for k in bits(t[a]):Q[k]^=t[b]
                h=len(system_cols(Q))
                S=[z for u,X in W.items() if (u&f).bit_count()%2 for z in X]
                candidates.append((len(S)-2*h,len(S),f,h,S))
            for _,_,f,h,S in sorted(candidates)[:args.slice_count]:
                if h>0:C.add(C.tally(S,h))
    if args.cross and d['type'] in args.cross_data:
        dat=args.cross_data[d['type']];assert set(dat['masks'])==set(d['masks'])
        F=defaultdict(set)
        for a,b,u,v,h in dat.get('rankdata',[]):
            if u not in A[a] or v not in A[b]:continue
            X,Y=A[a][u],A[b][v]
            if h[0]>=r:C.add(-X[0],-Y[0])
            else:
                assert h[0]==r-1
                if len(X)>1:C.add(-X[1],-Y[0])
                if len(Y)>1:C.add(-X[0],-Y[1])
                F[a,u,b].add(v);F[b,v,a].add(u)
        for (m,u,n),V in F.items():
            for v,w in combinations(V,2):C.add(-A[m][u][0],-A[n][v][0],-A[n][w][0])
    # Store separate proofs for one mode; a global disjoint union need
    # not mix constraints because maxima can be multiplied independently.
    zero=defaultdict(set);edges=defaultdict(set);cap1=defaultdict(set);records=[];checked=Counter();scans=0
    eig=sorted(A,key=lambda m:(len(A[m]),m));pairmemo=defaultdict(set)
    t0=time.monotonic()
    def solve(extra=()):
        with Cadical195(bootstrap_with=C.clauses,with_proof=True) as S:
            for E in extra:S.add_clause(E)
            S.conf_budget(args.conflicts)
            a=S.solve_limited()
            return a,S.get_proof() if a is False else None
    status=None;proof=None;planes=[]
    for m in eig:
      if len(A[m])>args.max_allowed:continue
      for u in sorted(A[m],key=lambda u:(-S0[m][u],u))[:args.max_rows]:
        if u in zero[m]:continue
        T0,R0=projected(T,R,m,[u]);W=scan(T0,R0,m,r-1);scans+=1
        g,_=projectors(R,m,[u])
        for v in A[m]:
            if u==v or v in zero[m]:continue
            k=tuple(sorted((u,v,u^v)))
            if k in pairmemo[m]:continue
            pairmemo[m].add(k)
            h=W[g(v)];checked[m]+=1
            if h[0]<r-args.plane_deficit:continue
            Z=[u for u in k if u in A[m]]
            if sum(len(A[m][u]) for u in Z)<=r-h[0]:continue
            records.append((m,k,h))
            if h[0]>=r:
                for x in Z:
                    if x not in zero[m]:C.add(-A[m][x][0]);zero[m].add(x)
            elif h[0]==r-1:
                for x in Z:
                    if len(A[m][x])>1 and x not in cap1[m]:C.add(-A[m][x][1]);cap1[m].add(x)
                for x,y in combinations(Z,2):
                    if (x,y) not in edges[m]:C.add(-A[m][x][0],-A[m][y][0]);edges[m].add((x,y))
                planes.append((m,k))
            else:
                V=[z for x in Z for z in A[m][x]]
                C.add(C.tally([-z for z in V],len(V)-(r-h[0])))
        if time.monotonic()-t0>args.timeout:break
      status,proof=solve()
      if status is False or time.monotonic()-t0>args.timeout:break
    e={'type':d['type'],'masks':d['masks'],'closed':False,'mode':'same-mode plane quotient',
       'scans':scans,'counts':checked,'plane_certificates':records,'banned':zero,'cap1':cap1,'plane_pairs':edges}
    if status is False:
        root=getattr(args,'proof_prefix','pair49_n14_same_mode_plane')
        dst=H/f'{root}_{d["type"]}{args.tag}'
        ff=dst.with_suffix('.cnf');pp=dst.with_suffix('.drat');oo=dst.with_suffix('.drat.log')
        ff.write_text(f'p cnf {C.n} {len(C.clauses)}'+chr(10)+chr(10).join(' '.join(map(str,L+[0])) for L in C.clauses)+chr(10))
        pp.write_text(chr(10).join(proof)+chr(10))
        drat=H.parent.parent/'rank48-public/proofs/drat-trim.run'
        assert drat.is_file()
        s=subprocess.run([str(drat),str(ff),str(pp)],capture_output=True,encoding='utf-8')
        oo.write_text(s.stdout+s.stderr);assert 's VERIFIED' in s.stdout
        e['closed']=True;e['DRAT_verified']=oo.name
    e['banned']={m:sorted(S) for m,S in zero.items()};e['cap1']={m:sorted(S) for m,S in cap1.items()};e['plane_pairs']={m:sorted(S) for m,S in edges.items()}
    return e
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--bounds',default='pair49_n14_low_two_step_prefix.json')
    a.add_argument('--rank',type=int,default=13);a.add_argument('--max-allowed',type=int,default=125)
    a.add_argument('--max-rows',type=int,default=200);a.add_argument('--timeout',type=int,default=24)
    a.add_argument('--conflicts',type=int,default=200000);a.add_argument('--tag',default='_prefix')
    a.add_argument('--ids',type=int,nargs='*');a.add_argument('--cross',action='store_true');a.add_argument('--plane-deficit',type=int,default=1);a.add_argument('--slice-count',type=int,default=0);a.add_argument('--cross-file',default='pair49_n14_deep_eligible_peeling_prefix_multiplicity.jsonl');a.add_argument('--all',action='store_true');a.add_argument('--limit',type=int,default=0);args=a.parse_args()
    args.cross_data={}
    if args.cross:
        p=H/args.cross_file
        for l in p.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            args.cross_data[u['type']]=u
    F=json.loads((H/args.bounds).read_text())['types']
    Q=json.loads((H/'pair49_n14_checkpoint.json').read_text())
    Z=set(Q['remaining_prefix_masks']);closed=set(Q['proved_masks'])
    jj=H/f'pair49_n14_same_mode_plane{args.tag}.jsonl';done=set()
    if jj.exists():
      for line in jj.read_text().splitlines():
        try:u=json.loads(line)
        except json.JSONDecodeError:continue
        done.add(u['type'])
    tested=0
    with jj.open('a') as f:
      for d in sorted(F,key=lambda d:(-len(d['masks']),d['type'])) if args.all else F:
        if args.ids and d['type'] not in args.ids:continue
        if d['type'] in done or d['certificate']['lower']!=args.rank or d['proved_no_binary']:continue
        if args.all:
            if set(d['masks'])<=closed:continue
        elif not (set(d['masks'])&Z):continue
        s=time.monotonic();u=examine(d,args)
        print(d['type'],d['rank_type'],len(d['masks']),u['closed'],u['counts'],len(u['plane_certificates']),round(time.monotonic()-s,3),flush=True)
        print(json.dumps(u,separators=(',',':')),file=f,flush=True)
        tested+=1
        if args.limit and tested>=args.limit:break
