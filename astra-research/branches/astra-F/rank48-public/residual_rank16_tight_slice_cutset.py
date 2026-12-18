#!/usr/bin/env python3
"""Rank16 exact search and necessary C coverage with tight/near-tight slice subspaces."""
from residual_rank16_nilpotent_global import *
from residual_rank17_saturated_pencil_exact import span
from pathlib import Path
from collections import Counter
import json,itertools,subprocess
def tight(C,T,X,near=True):
    S=slices(T,2);r=len(X);N=0;V={}
    def form(t,m,q):
        k=t,m,q
        if k not in V:
            z=False
            for i in bits(q):z=C.XOR(z,X[t][m][i])
            V[k]=z
        return V[k]
    for s in range(1,256):
        M=choose_comb(S,s);r0=rank(M)
        H=[form(t,2,s) for t in range(r)]
        C.add(C.tally(H,r0))
        if r0==8:continue
        hi=C.tally(H,r0+1)
        if near:hi2=C.tally(H,r0+2)
        U=[span(mat_trans(M)),span(M)];allmem=[]
        for m,Q in enumerate(U):
            J=[v for v,a in system([q for q in range(1,256) if all(not (q&u).bit_count()%2 for u in Q)]).values()]
            assert len(J)==8-r0
            F=True
            for t,y in enumerate(H):
                G=True
                for j in J:
                    a=form(t,m,j)
                    C.add(C.NEG(y),hi,C.NEG(a))
                    if near:G=C.AND(G,C.NEG(a))
                    N+=1
                if near:F=C.AND(F,C.OR(C.NEG(y),G))
            if near:allmem.append(F)
        if near:C.add(hi2,*allmem)
    print('tight slice implications',N,'near-tight disjunctions',near,flush=True)
def abstract(name,light,native,r=16):
    R=json.loads((D/(name+'_residual_8cube.json')).read_text());Q=[x%2 for x in R['residual']]
    T,revert,M,Mi=light_change(Q,light)
    C=CNF(native=native);X=[[[C.new() for k in range(8)] for m in range(2)]+[[n<8]+[C.new() for k in range(7)]] for n in range(r)]
    F=json.loads((D/(name+'_residual_nilpotent_pencil_windows.json')).read_text())
    def match(Y,a):
        A=True
        for j,y in enumerate(Y):A=C.AND(A,y if a>>j&1 else C.NEG(y))
        return A
    def val(t,q):
        a=False
        for j in bits(q):a=C.XOR(a,X[t][2][j])
        return a
    U=[]
    for i in range(8):
        A=[0,0,1<<i];U.append(revert([tuple(A)])[0][2])
    L=system(U)
    def dual(y):return sum(((y&u).bit_count()%2)<<j for j,u in enumerate(U))
    def eff(t,q):return val(t,dual(q))
    H0=[]
    for q,R in F[2].items():
        a=int(q);H=[eff(t,a) for t in range(r)]
        H0.append(H)
        E=[solve(L,u) for u in range(1,256) if not (a&u).bit_count()%2 and sum((u&s).bit_count()%2 for s in R['masks_s_mod_c'])==16]
        assert len(E)==2
        Z=[C.OR(*(match(row[2],m) for m in E)) for row in X]
        C.add(C.tally(Z+H+H,60-3*r))
    C.add(C.tally([C.OR(x,y) for x,y in zip(H0[0],H0[1])],7))
    D0={}
    for row in (D/'residual_light_idempotent_distance_201.log').read_text().splitlines():
        p,i,r0,s0=map(int,row.split())
        if p==light:D0[i]=r0
    assert len(D0)==127
    for x,d in D0.items():C.add(C.tally([eff(i,x) for i in range(8,16)],d))
    for i in range(r-1):
        if i==7:continue
        Y,Z=X[i][2][1:],X[i+1][2][1:];eq=True
        for y,z in reversed(list(zip(Y,Z))):
            C.add(C.NEG(eq),C.NEG(y),z);eq=C.AND(eq,C.NEG(C.XOR(y,z)))
    for a,b in itertools.product(range(r),range(2)):C.add(*X[a][b])
    return Q,T,C,X,revert
def solve_one(name,light,secs,mode):
    native=secs>0
    Q,T,C,X,revert=(abstract(name,light,native) if mode=='abstract' else (lambda x,t: (x[0],t,x[1],x[2],x[3]))(cfg(name,light,native),light_change([x%2 for x in json.loads((D/(name+'_residual_8cube.json')).read_text())['residual']],light)[0]))
    tight(C,T,X,near=True)
    s0=time.monotonic();P=D/(name+'_rank16_tightslice_'+str(light)+'_'+mode+('_cms' if native else '_cadical'))
    print('light',light,'mode',mode,'variables',C.n,'clauses',len(C.clauses),'xor',len(C.xors),flush=True)
    if native:
        B0=[p for p in (D.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()]
        assert len(B0)==1
        L=[' '.join(map(str,row+[0])) for row in C.clauses]+['x'+' '.join(map(str,([R[0] if b else -R[0]]+R[1:]+[0]))) for R,b in C.xors]
        f=P.with_suffix('.xcnf');f.write_text('p cnf %s %s\n'%(C.n,len(L))+'\n'.join(L)+'\n')
        p=subprocess.run([str(B0[0]),'--verb=0','--threads=1','--maxtime='+str(secs),str(f)],capture_output=True,text=True,timeout=secs+90)
        (D/(P.name+'_stdout.log')).write_text(p.stdout+p.stderr)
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
            (D/'proofs'/(P.name+'.cnf.gz')).write_bytes(gzip.compress(cnf,mtime=0))
            (D/'proofs'/(P.name+'.drat.gz')).write_bytes(gzip.compress(proof,mtime=0))
    print('rank16 tighslice result',r,'stats',st,'wall',round(time.monotonic()-s0,3),flush=True)
    R={'light_mask':light,'result':r,'stats':st}
    if r is True:
        SS={i:i in M for i in range(1,C.n+1)}
        U=revert([tuple(sum(C.val(v,SS)<<i for i,v in enumerate(y)) for y in row) for row in X])
        if mode=='abstract':
            print('SAT necessary C-code and tight-subspace feasibility',U,flush=True)
            R.update(masks=[c for a,b,c in U],auxiliary_A_B_C_subspace_hints=U)
        else:
            assert [sum((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in U)%2 for i,j,k in itertools.product(range(8),repeat=3)]==Q
            R.update(rank=16,masks=U);print('VERIFIED BINARY RANK16',U,flush=True)
            (D/(name+'_residual_rank16_binary_verified_tightslice.json')).write_text(json.dumps(R,separators=(',',':'))+'\n')
    P.with_suffix('.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
if __name__=='__main__':solve_one(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
