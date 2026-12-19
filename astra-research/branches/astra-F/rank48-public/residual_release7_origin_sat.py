#!/usr/bin/env python3
"""The three remaining origin inequalities for the seven-release saturated outer charts."""
import gzip
from itertools import product
from pathlib import Path
from residual_sat import CNF,Cadical195
D=Path(__file__).resolve().parent

def main():
    for row in (D/'residual_outer_matroid_contractions_fast_201_7.in').read_text().splitlines():
        tag,s,cap,*R=map(int,row.split());ds=R[:3];e=[R[j:j+3] for j in range(3,len(R),3)]
        assert len(e)==s==7 and cap==14
        assert all(len({(v[i],v[j]) for v in e})==s for i,j in [(0,1),(0,2),(1,2)])
        C=CNF();X=[[[C.new() for j in range(d)] for d in ds] for _ in range(s-1)]
        for i,j,k in product(*(range(d) for d in ds)):
            bit=sum(((a>>i)&(b>>j)&(c>>k)&1) for a,b,c in e)%2
            C.assert_parity([C.AND(C.AND(a[i],b[j]),c[k]) for a,b,c in X],bool(bit))
        S=Cadical195(bootstrap_with=C.clauses,with_proof=True);S.conf_budget(3000000);r=S.solve_limited()
        print('outer orbit',tag,ds,'rank <= 6 status',r,S.accum_stats(),flush=True)
        sname=D/'proofs'/f'release7_outer_matroid_{tag}_origin'
        if r is False:
            cnf=('p cnf %s %s\n'%(C.n,len(C.clauses))+'\n'.join(' '.join(map(str,row+[0])) for row in C.clauses)+'\n').encode()
            sname.with_suffix('.cnf.gz').write_bytes(gzip.compress(cnf,mtime=0))
            sname.with_suffix('.drat.gz').write_bytes(gzip.compress(('\n'.join(S.get_proof() or [])+'\n').encode(),mtime=0))
        elif r:
            M=set(S.get_model());T=[[sum((v in M)<<j for j,v in enumerate(f)) for f in t] for t in X]
            assert all((sum((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in T)^sum((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in e))%2==0 for i,j,k in product(*(range(d) for d in ds)))
            print('verified rank ≤6 example',T,flush=True)
        S.delete()
if __name__=='__main__':main()
