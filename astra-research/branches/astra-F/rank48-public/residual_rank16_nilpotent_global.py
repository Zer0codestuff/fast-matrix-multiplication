#!/usr/bin/env python3
"""Global rank16 F2 search with both light orbits and nilpotent cross-mode cuts."""
from residual_sat import *
from prepare_fano_coverage import get,D
from collections import defaultdict
def cfg(name,light,native,r=16):
    R=json.loads((D/(name+'_residual_8cube.json')).read_text());Q=[x%2 for x in R['residual']]
    T,revert,M,Mi=light_change(Q,light)
    C,X=encode(T,[],r,lex=True,light=True,even=(r==15),native=native)
    F=json.loads((D/(name+'_residual_nilpotent_pencil_windows.json')).read_text())
    all_H=[];all_planes=[]
    def fval(t,u,m):
        out=False
        for j in bits(u):out=C.XOR(out,X[t][m][j])
        return out
    def match(Y,a):
        A=True
        for j,y in enumerate(Y):A=C.AND(A,y if a>>j&1 else C.NEG(y))
        return A
    for m in range(3):
        def mix_mode(y):
            q=[0,0,0];q[m]=y;return revert([tuple(q)])[0][m]
        U=[mix_mode(1<<j) for j in range(8)]
        L=system(U);assert len(L)==8
        def dual(y):return sum(((y&u).bit_count()%2)<<j for j,u in enumerate(U))
        A0=list(map(int,F[m]));assert len(A0)==3 and A0[0]^A0[1]==A0[2]
        Hall=[]
        for a in A0:
            ah=dual(a);H=[fval(i,ah,m) for i in range(r)];Hall.append(H)
            C.add(C.tally(H,6 if r==15 else 4))
            S=F[m][str(a)]['masks_s_mod_c']
            EE=[solve(L,q) for q in range(1,256) if not (a&q).bit_count()%2 and sum((s&q).bit_count()%2 for s in S)==16]
            assert len(EE)==2
            E=[C.OR(*(match(Z[m],q) for q in EE)) for Z in X]
            C.add(C.tally(H+H+E,60-3*r))
        all_H.append(Hall);all_planes.append([dual(a) for a in A0[:2]])
        out=[C.OR(x,y) for x,y in zip(Hall[0],Hall[1])]
        C.add(C.tally(out,{15:11,16:7,17:6}[r]))
        for _,P in get(name,m)['full_rank_fano_planes']:
            x,y,z=map(dual,P)
            H=[C.NEG(C.OR(C.OR(fval(i,x,m),fval(i,y,m)),fval(i,z,m))) for i in range(r)]
            C.add(C.NEG(C.tally(H,r-14+1)))
    for m in range(3):
        for H in all_H[m]:
            above={n:C.tally(H,n+1) for n in range(4,8)}
            rk1=[];rk2=[]
            for k in range(3):
                if k==m:continue
                a,b=all_planes[k]
                support=[[] for i in range(4)]
                for t in range(r):
                    x,y=fval(t,a,k),fval(t,b,k)
                    for i in range(1,4):
                        support[i].append(C.AND(H[t],C.AND(x if i&1 else C.NEG(x),y if i&2 else C.NEG(y))))
                P=[C.tally(w,1) for w in support[1:]]
                rk1.append(C.tally(P,1));rk2.append(C.tally(P,2))
            # If m_c = 4, both projected spans vanish; m_c=5 => at most
            # one nonzero span, m_c=6 rules out ranks 2+1, m_c=7 rules out 2+2.
            for x in rk1:C.add(above[4],C.NEG(x))
            C.add(above[5],C.NEG(rk1[0]),C.NEG(rk1[1]))
            C.add(above[5],C.NEG(rk2[0]));C.add(above[5],C.NEG(rk2[1]))
            C.add(above[6],C.NEG(rk1[0]),C.NEG(rk2[1]))
            C.add(above[6],C.NEG(rk2[0]),C.NEG(rk1[1]))
            C.add(above[7],C.NEG(rk2[0]),C.NEG(rk2[1]))
    return Q,C,X,revert
def main(name,light,secs):
    native=secs>0
    Q,C,X,revert=cfg(name,light,native)
    s0=time.monotonic();P=D/(name+'_rank16_nilpotent_full_'+str(light)+('_cms' if native else '_cadical'))
    M=set()
    print('light',light,'variables',C.n,'clauses',len(C.clauses),'xor',len(C.xors),flush=True)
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
    print('full rank16 nilpotent result',r,'stats',st,'wall',round(time.monotonic()-s0,3),flush=True)
    R={'light_mask':light,'result':r,'stats':st}
    if r is True:
        SS={i:i in M for i in range(1,C.n+1)}
        U=revert([tuple(sum(C.val(v,SS)<<i for i,v in enumerate(y)) for y in row) for row in X])
        assert [sum((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in U)%2 for i,j,k in itertools.product(range(8),repeat=3)]==Q
        R.update(rank=16,masks=U);print('VERIFIED BINARY RANK16',U,flush=True)
        (D/(name+'_residual_rank16_binary_verified_nilpotent_sat.json')).write_text(json.dumps(R,separators=(',',':'))+'\n')
    P.with_suffix('.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
