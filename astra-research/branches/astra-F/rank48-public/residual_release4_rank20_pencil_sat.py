#!/usr/bin/env python3
"""Rank20 search in the first release4 orbit, with the minimal four terms visible on the quotient pencil."""
from residual_sat import *
from pathlib import Path
from residual_structure import rank,mat_trans
from collections import Counter
import json,itertools,time,subprocess
def prepare(name):
    R=json.loads((D/(name+'_residual_8cube.json')).read_text())
    X=json.loads((D/(name+'_anchor_release4_orbit_candidates.json')).read_text())['orbit_reps'][0][0]
    frozen={i:t for i,t in zip(R['frozen_ids'],R['frozen_tensor_factorization'])}
    F=[[sum((int(x)&1)<<i for i,x in enumerate(f)) for f in frozen[k]] for k in X]
    B=[[sum((u[j]&1)<<i for i,u in enumerate(E)) for j in range(8)] for E in R['ambient_integer_embeddings']]
    for t in F:
        for i,v in enumerate(t):
            if len(system(B[i]+[v]))>len(B[i]):B[i].append(v)
    ds=list(map(len,B));assert sorted(ds)==[10,11,11] and ds[2]==10
    I=[system(b) for b in B];U=[[solve(L,v) for L,v in zip(I,t)] for t in F]
    a,b,c=ds
    Q=[0]*(a*b*c)
    for i,j,k in itertools.product(range(8),repeat=3):
        Q[b*c*i+c*j+k]=R['residual'][64*i+8*j+k]&1
    for A,B0,C in U:
        for i,j,k in itertools.product(bits(A),bits(B0),bits(C)):Q[b*c*i+c*j+k]^=1
    G=[[t for t in U if (t[2]>>8)==1<<m] for m in range(2)]
    assert [len(g) for g in G]==[2,2]
    for g in G:
        assert rank([t[0] for t in g])==rank([t[1] for t in g])==2
    assert rank([t[0] for t in U])==rank([t[1] for t in U])==4
    return R,X,B,ds,Q,G
def enc(ds,Q,G,native,n=16,plant=None):
    a,b,c=ds;C=CNF(native=native)
    def lin2(U,v,j):
        y=False
        for p,q in zip(U,v):
            if q>>j&1:y=C.XOR(y,p)
        return y
    X=[]
    for group in range(2):
        U,V,B=zip(*G[group]);H=[]
        for i in range(2):
            A0=[C.new(),C.new()];B0=[C.new(),C.new()]
            H.append((A0,B0))
            A=[lin2(A0,U,j) for j in range(a)]
            D0=[lin2(B0,V,j) for j in range(b)]
            E=[C.new() for k in range(8)]+[j==group for j in range(2)]
            X.append([A,D0,E])
        for i,j in itertools.product(range(2),repeat=2):
            C.assert_parity([C.AND(t[0][i],t[1][j]) for t in H],i==j)
    for i in range(n):
        X.append([[C.new() for j in range(a)],[C.new() for j in range(b)],[C.new() for j in range(8)]+[False,False]])
    for i in range(4,len(X)-1):
        eq=True
        for x,y in reversed(list(zip(X[i][0],X[i+1][0]))):
            C.add(C.NEG(eq),C.NEG(x),y);eq=C.AND(eq,C.NEG(C.XOR(x,y)))
    if plant:
        for r,v in zip(X,plant):
            for m,(f,t) in enumerate(zip(r,v)):
                for j,u in enumerate(f):C.add(u if t>>j&1 else C.NEG(u))
    T=[[] for i in range(a*b*8)]
    for A,B,H in X:
        AB=[[C.AND(v,w) for w in B] for v in A]
        for i,j,k in itertools.product(range(a),range(b),range(8)):
            T[8*b*i+8*j+k].append(C.AND(AB[i][j],H[k]))
    for i,j,k in itertools.product(range(a),range(b),range(8)):
        C.assert_parity(T[8*b*i+8*j+k],Q[b*c*i+c*j+k])
    return C,X
def plant_fn(name,B,G):
    J=json.loads((D/(name+'_residual_rank17_binary_verified_flip_gauge0_integral.json')).read_text())['factors']
    R=json.loads((D/(name+'_residual_8cube.json')).read_text())
    I=[system(b) for b in B]
    T=[tuple(solve(L,sum((sum(a*b for a,b in zip(row,f))&1)<<j for j,row in enumerate(E))) for L,E,f in zip(I,R['ambient_integer_embeddings'],u)) for u in J]
    return [t for g in G for t in g]+sorted(T)
def main(name,secs,mode):
    R,I,BB,ds,Q,G=prepare(name);a,b,c=ds
    print('compressed dims',ds,'released anchors',I,'mode',mode,flush=True)
    if mode=='plant':
        n=17;V=plant_fn(name,BB,G);native=False
    else:n=16;V=None;native=mode=='cms'
    C,X=enc(ds,Q,G,native,n=n,plant=V)
    path=D/(name+'_release4_rank20_minimal_pencil_'+mode);start=time.monotonic();M=set()
    print('vars',C.n,'clauses',len(C.clauses),'native xor rows',len(C.xors),flush=True)
    if native:
        B0=[p for p in (D.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()]
        assert len(B0)==1
        L=[' '.join(map(str,row+[0])) for row in C.clauses]+['x'+' '.join(map(str,([R[0] if b else -R[0]]+R[1:]+[0]))) for R,b in C.xors]
        f=path.with_suffix('.xcnf');f.write_text('p cnf %s %s\n'%(C.n,len(L))+'\n'.join(L)+'\n')
        p=subprocess.run([str(B0[0]),'--verb=0','--threads=1','--maxtime='+str(secs),str(f)],capture_output=True,text=True,timeout=secs+90)
        (D/(path.name+'_stdout.log')).write_text(p.stdout+p.stderr)
        if 's SATISFIABLE' in p.stdout:
            r=True;M={int(v) for l in p.stdout.splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0}
        elif 's UNSATISFIABLE' in p.stdout:r=False
        else:r=None
        st={'returncode':p.returncode}
    else:
        S=Cadical195(bootstrap_with=C.clauses,with_proof=True);S.conf_budget(secs)
        r=S.solve_limited();st=S.accum_stats()
        if r is True:M={v for v in S.get_model() if v>0}
        if r is False:
            cnf=('p cnf %d %d\n'%(C.n,len(C.clauses))+'\n'.join(' '.join(map(str,row+[0])) for row in C.clauses)+'\n').encode()
            proof=('\n'.join(S.get_proof())+'\n').encode()
            (D/'proofs'/(path.name+'.cnf.gz')).write_bytes(gzip.compress(cnf,mtime=0))
            (D/'proofs'/(path.name+'.drat.gz')).write_bytes(gzip.compress(proof,mtime=0))
    print('result',r,'stats',st,'wall',round(time.monotonic()-start,3),flush=True)
    J={'dims':ds,'released_ids':I,'target_rank':n+4,'result':r,'stats':st}
    if r is True:
        SS={i:i in M for i in range(1,C.n+1)}
        U=[tuple(sum(C.val(v,SS)<<i for i,v in enumerate(y)) for y in row) for row in X]
        assert [sum((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in U)%2 for i,j,k in itertools.product(*(range(u) for u in ds))]==Q
        J['masks_in_compressed_shape']=U
        J['masks_16dim']=[[xor_words(v for i,v in enumerate(E) if t>>i&1) for E,t in zip(BB,z)] for z in U]
        print('VERIFIED binary rank',len(U),'released residue',flush=True)
    path.with_suffix('.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],int(sys.argv[2]),sys.argv[3])
