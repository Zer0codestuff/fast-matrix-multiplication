#!/usr/bin/env python3
"""Independent exact profile encoding for abstract r=15 factor multiplicity covers."""
from pathlib import Path
import itertools,json,time,sys,gzip,hashlib
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'sat-local/vendor'))
from prepare_fano_coverage import get
from residual_sat import CNF
from pysat.solvers import Cadical195
from pysat.card import CardEnc,EncType
def gen(r,n):
    if n==0:
        if r==0:yield ()
        return
    for i in range(min(r,3)+1):
        for v in gen(r-i,n-1):yield (i,*v)
def pattern_weights(P):
    return [sum(P[i] for i in range(8) if (i&x).bit_count()%2) for x in range(8)]
PROF=[P for P in gen(15,8) if P[0]<=1 and min(pattern_weights(P)[1:])>=8]
assert len(PROF)==36
W=list(map(pattern_weights,PROF))
def solve_cover(case=2,threshold=100000):
    name=('4x4x4_48_201','4x4x4_48_canonical')[case//3];axis=case%3
    S=get(name,axis);rk=S['rank_each_nonzero_slice'];flats=S['full_rank_fano_planes']
    basis=[v for _,v in flats]
    pat=[[sum(((u&v).bit_count()&1)<<j for j,u in enumerate(B)) for v in range(256)] for B in basis]
    T=CNF();V={v:[T.new() for _ in range(1 if any(t[v]==0 for t in pat) else 3)] for v in range(1,256)}
    for vs in V.values():
        for a,b in zip(vs,vs[1:]):T.add(a,-b)
    Z=[T.new() for i in range(8)]
    L={0:False}
    for x in range(1,256):
        a=x&-x;L[x]=T.XOR(L[x^a],Z[a.bit_length()-1])
    guards=[]
    for j in range(len(basis)):
        xx=[T.new() for i in PROF];guards.append(xx)
        T.add(*xx)
        for a,b in itertools.combinations(xx,2):T.add(-a,-b)
        totals=[]
        for k in range(8):
            lits=[a for v,lst in V.items() if pat[j][v]==k for a in lst]
            dp=[True,False,False,False,False]
            for a in lits:
                for i in (4,3,2,1):dp[i]=T.OR(dp[i],T.AND(dp[i-1],a))
            totals.append(dp)
        for i,v in enumerate(xx):
            P=PROF[i]
            for k,q in enumerate(P):
                T.add(-v,totals[k][q])
                T.add(-v,T.NEG(totals[k][q+1]))
            for k in range(3):T.add(-v,L[basis[j][k]] if W[i][1<<k]&1 else T.NEG(L[basis[j][k]]))
    for j,k in itertools.combinations(range(len(basis)),2):
        X=[sum(b<<i for i,b in enumerate([])) for q in ()] # no arithmetic dependency on the external sources
        mon=lambda q,t:fold(q,[b for b in t])
        B0={mon(q,basis[j]):q for q in range(1,8)};B1={mon(q,basis[k]):q for q in range(1,8)}
        shared=set(B0)&set(B1)
        if shared:
            for a,b in itertools.product(range(len(PROF)),repeat=2):
                if any(W[a][B0[x]]!=W[b][B1[x]] for x in shared):T.add(-guards[j][a],-guards[k][b])
    found=[]
    covered=set().union(*(S0 for S0,_ in flats))
    # Add constraints only as needed; initial proof already includes all local profile conditions.
    future=[v for v in range(1,256) if v not in covered]
    applied=set()
    def assign(v):
        assert v not in applied
        A=[x for w,lst in V.items() if not (v&w).bit_count()%2 for x in lst]
        c=CardEnc.atmost(lits=A,bound=15-rk[v-1],top_id=T.n,encoding=EncType.seqcounter)
        T.n=c.nv
        T.clauses.extend(c.clauses);applied.add(v)
        return c.clauses
    for x in future:
        if rk[x-1]==8:assign(x)
    out={}
    meta_path=D/(name+f'_fano_profile15_axis{axis}.json')
    with Cadical195(bootstrap_with=T.clauses,with_proof=True) as S0:
        for i in range(12):
            S0.conf_budget(threshold)
            now=time.monotonic();z=S0.solve_limited();stats=S0.accum_stats()
            out={'case':case,'rank_hypothesis':15,'sat':z,'round':i,'constraints':len(T.clauses),'variables':T.n,'solver_stats':stats,'elapsed':time.monotonic()-now,'active_extra_slice_inequalities':len(applied),'exact_profiles':len(PROF)}
            print(out,flush=True)
            if z is False:
                txt=('p cnf %d %d\n'%(T.n,len(T.clauses))+'\n'.join(' '.join(map(str,row+[0])) for row in T.clauses)+'\n').encode()
                drat=('\n'.join(S0.get_proof())+'\n').encode()
                pref=D/'proofs'/f'fano_profile15_residual_case{case}'
                pref.with_suffix('.cnf.gz').write_bytes(gzip.compress(txt,mtime=0))
                pref.with_suffix('.drat.gz').write_bytes(gzip.compress(drat,mtime=0))
                out.update({'proof_file_prefix':pref.name,'cnf_sha256':hashlib.sha256(txt).hexdigest(),'drat_sha256':hashlib.sha256(drat).hexdigest()})
                break
            if z is None:break
            M={v for v in S0.get_model() if v>0}
            counts={v:sum(a in M for a in val) for v,val in V.items()}
            assert sum(counts.values())==15
            good={x:sum(n for v,n in counts.items() if (x&v).bit_count()%2) for x in range(1,256)}
            bad=[v for v in future if good[v]<rk[v-1]]
            if not bad:
                out.update({'abstract_direction_multiplicities':{v:k for v,k in counts.items() if k},'minimum_slack_all_slices':min(good[v]-rk[v-1] for v in good)})
                assert all(good[v]>=rk[v-1] for v in good);print(out,flush=True);break
            for v in bad:S0.append_formula(assign(v))
    meta_path.write_text(json.dumps(out,indent=2)+'\n')
def fold(q,t):
    v=0
    for j,x in enumerate(t):
        if q>>j&1:v^=x
    return v
if __name__=='__main__':solve_cover(int(sys.argv[1]) if len(sys.argv)>1 else 2,int(sys.argv[2]) if len(sys.argv)>2 else 100000)
