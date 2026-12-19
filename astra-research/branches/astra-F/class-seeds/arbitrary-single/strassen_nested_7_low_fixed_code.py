#!/usr/bin/env python3
"""Try real exact CP factorizations with a third factor code fixed by the atlas."""
from pair49_n13_deep_exact_sat import *
from pair49_n12_local_fano import fast_relative,apply_fast
import argparse

def factor_code(D,X,d):
    L=[j for j,n in enumerate(D) for _ in range(n)];n=len(L)
    W=[v for v in range(1<<n) if not xor_words(L[j] for j in bits(v))]
    assert len(W)==1<<d==len(X) and len(set(X))==len(X)
    U=[0];occ={0}
    for v in sorted(W,key=lambda z:(z.bit_count(),z)):
        if v in occ:continue
        U.extend([x^v for x in list(U)]);occ.update(U)
    A=dict(zip(X,U))
    assert len(A)==1<<d and A[0]==0
    return [sum(1<<k for k in range(d) if A[1<<k]>>j&1) for j in range(n)]

def solve(T,R,mode,C,tag,seconds,disjoint=False):
    a,b=(mode+1)%3,(mode+2)%3;Ra,Rb,Rc=R[a],R[b],R[mode];n=len(C)
    slices=[xor_words(sum(t[b]<<(j*Rb) for j in bits(t[a])) for t in T if t[mode]>>k&1) for k in range(Rc)]
    mat={}
    for k,H0 in enumerate(slices):
        p=sum(1<<j for j,x in enumerate(C) if x>>k&1);z=H0
        while p:
            j=p.bit_length()-1
            if j not in mat:mat[j]=(p,z);break
            x,y=mat[j];p^=x;z^=y
        assert p and len(mat)==k+1
    assert len(mat)==Rc
    X=CNF(native=True);U=[[X.new() for j in range(Ra)] for _ in C];V=[[X.new() for j in range(Rb)] for _ in C]
    D=[[X.AND(x,y) for x in u for y in v] for u,v in zip(U,V)]
    for i,(u,v,c) in enumerate(zip(U,V,C)):
        assert c
        X.add(*u);X.add(*v)
        if disjoint:
            for t in T:
                if t[mode]!=c:continue
                X.add(*[-x if t[a]>>j&1 else x for j,x in enumerate(u)],*[-x if t[b]>>j&1 else x for j,x in enumerate(v)])
        for k in range(i):
            if C[k]!=c:continue
            u0=U[k]+V[k];u1=u+v;z=True
            for x,y in reversed(list(zip(u0,u1))):
                X.add(X.NEG(z),X.NEG(x),y);z=X.AND(z,X.NEG(X.XOR(x,y)))
            X.add(X.NEG(z))
    for m,(q,H0) in mat.items():
        for j in range(Ra*Rb):
            X.assert_parity([D[k][j] for k in bits(q)],bool(H0>>j&1))
    root=H/('strassen_nested_7_fixed_code_'+tag)
    P=root.with_suffix('.xcnf')
    lines=[' '.join(map(str,row+[0])) for row in X.clauses]
    lines+=['x'+' '.join(map(str,([R[0] if z else -R[0]]+R[1:]+[0]))) for R,z in X.xors]
    P.write_text(f'p cnf {X.n} {len(lines)}'+chr(10)+chr(10).join(lines)+chr(10))
    ex=[p for p in (H.parent.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()];assert len(ex)==1
    p=subprocess.run([str(ex[0]),'--verb=0','--threads=1','--maxtime='+str(seconds),str(P)],
      encoding='utf-8',capture_output=True,timeout=seconds+35)
    L=p.stdout+p.stderr;root.with_suffix('.solver.log').write_text(L)
    status=True if 's SATISFIABLE' in L else False if 's UNSATISFIABLE' in L else None
    W=None
    if status:
        S={int(x) for l in L.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
        W=[]
        for i,c in enumerate(C):
            t=[0,0,0];t[mode]=c;t[a]=sum(1<<k for k,v in enumerate(U[i]) if v in S);t[b]=sum(1<<k for k,v in enumerate(V[i]) if v in S)
            W.append(tuple(t))
        assert all(all(x) for x in W) and xor_words(rank1(*x,R) for x in W)==xor_words(rank1(*x,R) for x in T)
    print(tag,status,len(C),X.n,len(lines),flush=True)
    return status,W

def main(args):
    F=json.loads((H/'pair49_deep_removals_classified_n12_nested7.json').read_text())
    Y=json.loads((H/args.atlas).read_text());i,m=Y['type'],Y['mode'];d=F[i]
    T,R=d['terms'],d['rank_type']
    S=[tuple(map(int,l.split())) for l in (H/'strassen_nested_seed49_5081_7.in').read_text().splitlines()[1:]]
    for j,(D,st,t,M) in enumerate(Y['models']):
        if st!='compatible':continue
        C=factor_code(D,M,R[m])
        z,W=solve(T,R,m,C,f'{i}_mode{m}_orbit{j}',args.seconds,True)
        if not z:continue
        out=[]
        for u in d['masks']:
            A=set(bits(u));r=fast_relative(S,u,d,12)
            X=[x for k,x in enumerate(S) if k not in A]+[apply_fast(x,r) for x in W]
            assert len(X)==48 and xor_words(rank1(*x,shape) for x in X)==goal
            f=member(system_cols(jacobian(X,shape)),residual(X,shape,goal))
            out.append({'mask':u,'terms_mod2':X,'compatible_mod4':f})
            if f:print('MOD4 COMPATIBLE',i,j,u,flush=True)
        (H/f'strassen_nested_7_fixed_code_{i}_mode{m}_orbit{j}_ambient.json').write_text(json.dumps(out,separators=(',',':'))+chr(10))
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('atlas');a.add_argument('--seconds',type=int,default=120);main(a.parse_args())
