#!/usr/bin/env python3
'''Hard-five binary rank21: exact projection cuts + progressively constrained boundary equations.'''
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
import sys,argparse,json,time,gzip
from residual_sat import CNF,Cadical195
from residual_release4_minimal_outer_substitution import compatible,mul
from residual_structure import xor_words
D=Path(__file__).resolve().parent
Z0=(0,0,0)

def on(L,v):
    while v>>8:
        k=v.bit_length()-9
        if L[k]:v^=L[k]
        else:
            W=list(L);W[k]=v;return tuple(W)
    return None if v else L

def policies(A):
    O={}
    for J in product(range(3),repeat=len(A)):
        L=[Z0]*3
        for m,t in zip(J,A):
            v=on(L[m],t[m])
            if v is None:break
            L[m]=v
        else:O.setdefault(tuple(L),J)
    return O

def witness(A,O,T,maxnodes):
    # Deduplicate symbolic states and skip candidates with no exterior coordinates.
    I=[i for i,t in enumerate(T) if any(v>>8 for v in t)];I.sort(key=lambda i:-sum(v>>8!=0 for v in T[i]));d=len(I);V=[T[i] for i in I]
    seen=set();nodes=0
    def go(k,L,n):
        nonlocal nodes
        if not n:return ()
        if k+n>d:return False
        key=(k,L,n)
        if key in seen:return False
        nodes+=1
        if nodes>maxnodes:return None
        S=[on(L[m],v) for m,v in enumerate(V[k])]
        for m in sorted(range(3),key=lambda j:S[j]!=L[j]):
            q=S[m]
            if q is None:continue
            M=list(L);M[m]=q
            ans=go(k+1,tuple(M),n-1)
            if ans is None:return None
            if ans is not False:return ((I[k],m),)+ans
        ans=go(k+1,L,n)
        if ans is False:seen.add(key)
        return ans
    for L,J in O.items():
        ans=go(0,L,5)
        if ans is None:return None,nodes
        if ans is not False:
            X=tuple(tuple(i for i,k in ans if k==m) for m in range(3))
            W=[compatible([t[m] for t,j in zip(A,J) if j==m]+[T[i][m] for i in X[m]]) for m in range(3)]
            def f(x,m):return (x&255)^mul(W[m],x>>8)
            assert all(w is not None for w in W) and all(f(t[m],m)==0 for t,m in zip(A,J))
            assert all(not f(T[i][m],m) for i,m in ans)
            return (J,X,W),nodes
    return False,nodes

def main(args):
    n='4x4x4_48_201';J=json.loads((D/(n+'_release5_hard_embedding.json')).read_text());A=J['outer_factors'];Q=[(J['slices'][k]>>(11*i+j))&1 for i,j,k in product(range(11),repeat=3)]
    N=21;C=CNF();X=[[[C.new() for k in range(11)] for m in range(3)] for i in range(N)]
    def fold(f,vs,start=False):
        for v in vs:start=f(start,v)
        return start
    def Or(vs):return fold(C.OR,vs)
    for T in X:
        for v in T:C.add(*v)
    for i in range(N-1):
        eq=True
        for v,w in reversed(list(zip(sum(X[i],[]),sum(X[i+1],[])))):
            C.add(C.NEG(eq),C.NEG(v),w);eq=C.AND(eq,C.NEG(C.XOR(v,w)))
        C.add(C.NEG(eq))
    O=policies(A);OC=set()
    for L,J0 in O.items():
        W=[compatible([t[i] for t,m in zip(A,J0) if m==i]) for i in range(3)];OC.add(tuple(map(tuple,W)))
    def concrete(F):
        zs=[]
        for T in X:
            zp=[]
            for i,G in enumerate(T):
                W=F[i]
                zp.append(C.NEG(Or(fold(C.XOR,(G[8+j] for j,u in enumerate(W) if u>>b&1),G[b]) for b in range(8))))
            zs.append(Or(zp))
        C.add(C.NEG(C.tally(zs,5)))
    for p in sorted(OC):concrete(p)
    seen_eq=set();eqs=[]
    def impose(c):
        i,j,k=c;s=(i*11+j)*11+k
        assert c not in seen_eq;seen_eq.add(c);eqs.append(c)
        C.assert_parity([C.AND(C.AND(a[i],b[j]),z[k]) for a,b,z in X],bool(Q[s]))
    for c in product(range(11),repeat=3):
        inside=sum(x>=8 for x in c)
        if inside>=args.exterior or (inside==1 and any(x>=8 and args.single_modes>>i&1 for i,x in enumerate(c))):impose(c)
    def span(W):
        X={0}
        for v in W:X|={x^v for x in X}
        return tuple(sorted(X))
    CC={};LC={};WC={};DC=set()
    def wbad(k,I,const):
        key=k,I,const
        if key in LC:return LC[key]
        vk=k,I
        if vk not in WC:WC[vk]=[fold(C.XOR,(X[i][k][j] for i in I)) for j in range(11)]
        W=WC[vk]
        e=C.NEG(Or(W[j] if not(const>>j&1) else C.NEG(W[j]) for j in range(8,11)))
        n=Or(W[j] if not(const>>j&1) else C.NEG(W[j]) for j in range(8))
        LC[key]=C.AND(e,n);return LC[key]
    def incompat(k,I,Old):
        if not I:return False
        q=k,I,Old
        if q not in CC:CC[q]=Or(wbad(k,V,d) for r in range(1,len(I)+1) for V in combinations(I,r) for d in Old)
        return CC[q]
    def symbolic(J0,I):
        I=tuple(tuple(sorted(x)) for x in I)
        q=J0,I
        assert q not in DC;DC.add(q)
        C.add(*(incompat(k,I[k],span([t[k] for t,m in zip(A,J0) if m==k])) for k in range(3)))
    GS=set();MS={}
    def rule_generator(J0,I,T):
        old=[tuple(t[k] for t,m in zip(A,J0) if m==k) for k in range(3)]
        Q=[]
        for k in range(3):
            L=Z0
            for u in old[k]:L=on(L,u);assert L is not None
            z=[]
            for i in sorted(I[k]):
                W=on(L,T[i][k]);assert W is not None
                if W!=L:z.append(i)
                L=W
            Q.append(tuple(z));assert len(old[k])+len(z)<=3
        key=J0,tuple(Q);assert key not in GS;GS.add(key)
        terms=[]
        for i in range(N):
            A0=[]
            for k,V in enumerate(Q):
                cache=i,k,V,span(old[k])
                if cache not in MS:
                    p=[]
                    for d in range(len(V)+1):
                        for U in combinations(V,d):
                            J=tuple(sorted(sym for sym in (set(U)^{i})))
                            for v in cache[3]:
                                if not J:
                                    p.append(v==0);continue
                                W=[fold(C.XOR,(X[j][k][t] for j in J)) for t in range(11)]
                                p.append(C.NEG(Or(w if not (v>>j&1) else C.NEG(w) for j,w in enumerate(W))))
                    MS[cache]=Or(p)
                A0.append(MS[cache])
            terms.append(Or(A0))
        C.add(C.NEG(C.tally(terms,5)),*(incompat(k,Q[k],span(old[k])) for k in range(3)))
        return Q
    S=Cadical195(bootstrap_with=C.clauses,with_proof=False);np=len(C.clauses);time0=time.monotonic();notes=[];full_models=[];egraded=0
    path=D/f'residual_release5_general_projection_cegis_{args.tag}'
    print('base projections',len(OC),'equations',len(eqs),'vars',C.n,'clauses',len(C.clauses),flush=True)
    r=None;tested=0;T=None
    for j in range(args.iters):
        if time.monotonic()-time0>args.seconds:break
        S.conf_budget(args.conflicts);r=S.solve_limited();tested=j+1
        if r is False:print('UNSAT current necessary model; requires static proof checking',tested,flush=True);break
        if r is None:
            if tested%10==0:print('budget yield',tested,'notes',len(notes),'equations',len(eqs),'elapsed',round(time.monotonic()-time0,1),flush=True)
            continue
        V={i for i in S.get_model() if i>0};T=[tuple(sum((v in V)<<i for i,v in enumerate(f)) for f in t) for t in X]
        assert all(all(t) for t in T)
        z,D0=witness(A,O,T,args.nodes)
        vals=[xor_words((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in T) for i,j,k in product(range(11),repeat=3)]
        assert all(vals[(i*11+j)*11+k]==Q[(i*11+j)*11+k] for i,j,k in eqs)
        if vals==Q:
            assert not z
            print('VERIFIED FULL RANK21 FACTORS',T,flush=True);break
        if z:
            J0,I,W=z
            if args.generated_cuts:notes.append((J0,I,W,rule_generator(J0,I,T)))
            else:symbolic(J0,I);notes.append((J0,I,W))
            kind='projection'
            if args.concrete_cuts:
                F=tuple(map(tuple,W))
                if F not in OC:OC.add(F);concrete(F)
        else:
            if z is False:
                full_models.append((T,len(eqs),D0));print('no 5-kill projection on this necessary model',tested,'checked',D0,'inner violations',sum(a!=b for a,b in zip(vals,Q)),flush=True)
            # Add all present violations in the exterior layer closest to full information.
            Y=[c for k,c in enumerate(product(range(11),repeat=3)) if vals[k]!=Q[k]]
            smax=max(sum(x>=8 for x in c) for c in Y)
            for c in Y:
                if sum(x>=8 for x in c)==smax:impose(c)
            egraded+=1;kind='equations'
        S.append_formula(C.clauses[np:]);np=len(C.clauses)
        if tested%5==0:print('iter',tested,'type',kind,'projection cuts',len(notes),'tensor equations',len(eqs),'clauses',np,'nodes',D0,'elapsed',round(time.monotonic()-time0,1),flush=True)
    H={'tested':tested,'res':r if r is not True else ('verified-rank21' if vals==Q else 'bounded-lazy-search-not-resolved'),'notes':notes,'tensor_equations':eqs,'projection_surviving_models':full_models,'new_equation_rounds':egraded,'stats':S.accum_stats(),'factors':T if r is True and vals==Q else None}
    path.with_suffix('.json').write_text(json.dumps(H,separators=(',',':'))+'\n')
    if r is False:
        with gzip.open(str(path)+'.cnf.gz','wt',compresslevel=3) as f:
            f.write(f'p cnf {C.n} {np}\n')
            for t in C.clauses:f.write(' '.join(map(str,t+[0]))+'\n')
    print('status',r,'projection cuts',len(notes),'equations',len(eqs),'stats',H['stats'],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--tag',default='double');p.add_argument('--generated-cuts',action='store_true');p.add_argument('--concrete-cuts',action='store_true');p.add_argument('--single-modes',type=int,default=0);p.add_argument('--exterior',type=int,default=2);p.add_argument('--iters',type=int,default=300);p.add_argument('--seconds',type=int,default=180);p.add_argument('--conflicts',type=int,default=200000);p.add_argument('--nodes',type=int,default=350000);main(p.parse_args())
