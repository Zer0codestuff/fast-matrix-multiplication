#!/usr/bin/env python3
"""Try complete binary residual rank16 after prescribing a necessary C-support code."""
from residual_sat import *
from pathlib import Path
import itertools,json,time,subprocess
def main(name,path,light,secs):
    R=json.loads((D/(name+'_residual_8cube.json')).read_text());Q=[x%2 for x in R['residual']]
    X0=json.loads(path.read_text())['masks'];assert len(X0)==16
    X=sorted(X0,key=lambda u:((u&light).bit_count()%2==0,u))
    assert sum((u&light).bit_count()%2 for u in X)==8
    T,revert,M,Mi=light_change(Q,light)
    rows=[light]+[1<<i for i in range(8) if i!=next(bits(light))]
    X=[sum(((a&c).bit_count()%2)<<j for j,a in enumerate(rows)) for c in X]
    # A/B variables and dyad rank-one gates only; all C labels known.
    C=CNF(native=(secs>0))
    V=[[[C.new() for i in range(8)] for m in range(2)] for t in X]
    for i,j in itertools.product(range(8),repeat=2):
        C.assert_parity([C.AND(u,v) for u,v in zip(V[i][0],V[j][1])],i==j)
    for i in range(15):
        if X[i]!=X[i+1]:continue
        eq=True
        for a,b in reversed(list(zip(V[i][0],V[i+1][0]))):
            C.add(C.NEG(eq),C.NEG(a),b);eq=C.AND(eq,C.NEG(C.XOR(a,b)))
    for i,j in itertools.product(range(8),repeat=2):
        U=[C.AND(t[0][i],t[1][j]) for t in V]
        for k in range(8):
            C.assert_parity([v for v,x in zip(U,X) if x>>k&1],T[64*i+8*j+k])
    p0=D/(path.stem+'_full_AB_'+('cms' if secs>0 else 'cadical'))
    print('fixed C code',path.name,'light',light,'variables',C.n,'CNF',len(C.clauses),'XOR',len(C.xors),flush=True)
    s0=time.monotonic();M=set()
    if secs>0:
        B=[p for p in (D.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()];assert len(B)==1
        L=[' '.join(map(str,row+[0])) for row in C.clauses]+['x'+' '.join(map(str,([R[0] if b else -R[0]]+R[1:]+[0]))) for R,b in C.xors]
        f=p0.with_suffix('.xcnf');f.write_text('p cnf %s %s\n'%(C.n,len(L))+'\n'.join(L)+'\n')
        p=subprocess.run([str(B[0]),'--verb=0','--threads=1','--maxtime='+str(secs),str(f)],capture_output=True,text=True,timeout=secs+90)
        (D/(p0.name+'_stdout.log')).write_text(p.stdout+p.stderr)
        if 's SATISFIABLE' in p.stdout:
            r=True;M={int(v) for l in p.stdout.splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0}
        elif 's UNSATISFIABLE' in p.stdout:r=False
        else:r=None
        st={'returncode':p.returncode}
    else:
        S=Cadical195(bootstrap_with=C.clauses,with_proof=True);S.conf_budget(-secs)
        r=S.solve_limited();st=S.accum_stats()
        if r is True:M={v for v in S.get_model() if v>0}
        if r is False:
            cnf=('p cnf %d %d\n'%(C.n,len(C.clauses))+'\n'.join(' '.join(map(str,row+[0])) for row in C.clauses)+'\n').encode()
            proof=('\n'.join(S.get_proof())+'\n').encode()
            (D/'proofs'/(p0.name+'.cnf.gz')).write_bytes(gzip.compress(cnf,mtime=0))
            (D/'proofs'/(p0.name+'.drat.gz')).write_bytes(gzip.compress(proof,mtime=0))
    print('full rank16 fixed C code result',r,'stats',st,'wall',round(time.monotonic()-s0,3),flush=True)
    R={'light_mask':light,'result':r,'stats':st}
    if r is True:
        SS={i:i in M for i in range(1,C.n+1)}
        U=revert([tuple(sum(C.val(v,SS)<<j for j,v in enumerate(y)) for y in row)+(z,) for row,z in zip(V,X)])
        assert [sum((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in U)%2 for i,j,k in itertools.product(range(8),repeat=3)]==Q
        R.update(rank=16,masks=U);print('VERIFIED BINARY RANK16',U,flush=True)
        (D/(name+'_residual_rank16_binary_verified_fixed_C_code.json')).write_text(json.dumps(R,separators=(',',':'))+'\n')
    p0.with_suffix('.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],Path(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
