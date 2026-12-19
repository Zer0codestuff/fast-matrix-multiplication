#!/usr/bin/env python3
"""Exact rank search for two overlapping 4^3 blocks on a single shared line per mode."""
from pair49_n13_deep_exact_sat import *
from strassen_nested_7_n13_additivity import quotient_replay
from strassen_nested_7_n13_amalgam import matrix_rank
from pair49_n12_local_fano import fast_relative,apply_fast
from random import Random
from types import SimpleNamespace
import argparse
from itertools import permutations

def rank4(T):
    assert matrix_rank(T)==[4]*3
    for n in range(4,min(6,len(T)-1)+1):
        if quotient_replay(T,n)['contains_target'] is not None:return n
    return len(T)

def exact_catalog(T):
    F=json.loads((H/'strassen_rank7_full_fano.json').read_text())['decompositions'];S=list(map(tuple,F[0]));T=list(map(tuple,T))
    assert len(S)==len(T)==7
    I=[]
    for m in range(3):
        J=[]
        for k,t in enumerate(S):
            if len(system_cols([S[j][m] for j in J]+[t[m]]))>len(J):J.append(k)
        assert len(J)==4;I.append(J)
    for p in permutations(range(7)):
        maps=[]
        for m in range(3):
            X=solve_system([S[j][m] for j in I[m]],[T[p[j]][m] for j in I[m]],4)
            if X is None or len(system_cols(X))!=4:break
            if any(xor_words(X[k] for k in bits(u[m]))!=T[j][m] for u,j in zip(S,p)):break
            maps.append(X)
        if len(maps)!=3:continue
        L=[tuple(tuple(xor_words(maps[m][k] for k in bits(v[m])) for m in range(3)) for v in U) for U in F]
        assert len(L)==36 and len({t for u in L for t in u})==252
        assert all(xor_words(rank1(*x,[4]*3) for x in U)==xor_words(rank1(*x,[4]*3) for x in T) for U in L)
        return L
    raise AssertionError('no certified GL4^3 orbit of inner M2 found')

def main(args):
  F=json.loads((H/'strassen_nested_7_n13_amalgam.json').read_text());K=json.loads((H/'pair49_deep_removals_classified_n13_nested7.json').read_text())
  S=[tuple(map(int,l.split())) for l in (H/'strassen_nested_seed49_5081_7.in').read_text().splitlines()[1:]]
  for w in F:
    i=w['type']
    if args.ids and i not in args.ids:continue
    J=w['witnesses'];assert len(J)==1
    j=J[0];T=list(map(tuple,j['terms']));R=[7]*3;n=args.rank
    Y=[(1,2,3),(4,5,6)]
    D={'terms':T,'rank_type':R, 'certificate':{'lower':n}}
    C,X,target=encode(D,SimpleNamespace(rank=n,strong=True,disjoint=args.disjoint))
    def disj(Y):
      z=False
      for y in Y:z=C.OR(z,y)
      return z
    def conj(Y):
      z=True
      for y in Y:z=C.AND(z,y)
      return z
    def equal(U,V):return conj(C.NEG(C.XOR(x,y)) for x,y in zip(U,V,strict=True))
    def lin(U,v):
      z=False
      for k in bits(v):z=C.XOR(z,U[k])
      return z
    act=[[[disj(t[m][k] for k in Y[b]) for b in range(2)] for m in range(3)] for t in X]
    stats=Counter();ranks=[]
    for b in range(2):
      p=tuple((0,*Y[b]));q=tuple(Y[1-b]);rot=lambda v:sum((v>>k&1)<<l for l,k in enumerate(p))
      Z=[tuple(map(rot,t)) for t in T];Z=[t for t in Z if all(t)]
      V=[v for v in Z if v!=(1,1,1)]
      vals=[rank4(V),rank4(V+[(1,1,1)])];ranks.append(vals)
      cat=exact_catalog(V+[(1,1,1)]) if args.opt7 else None
      opt_remaining=args.opt7
      W=[]
      for f in product(range(8),repeat=3):
        P=[]
        for t in T:
             P.append(tuple(rot(t[m])^sum((t[m]>>q[k])&1 for k in bits(f[m]))%2 for m in range(3)))
        U=xor_words(rank1(*a,[4,4,4]) for a in P);base=xor_words(rank1(*a,[4,4,4]) for a in V)
        z=U^base;assert z in (0,1)
        W.append((f,vals[z]))
      before=W[0];Random(args.seed+b).shuffle(W);W=[before]+sorted((x for x in W if x!=before),key=lambda x:-x[1])[:args.cuts]
      for f,r in W:
        P1=[[[lin(t[m],1|sum(1<<q[s] for s in bits(f[m])))]+[t[m][z] for z in Y[b]] for m in range(3)] for t in X]
        A1=[conj(disj(U) for U in t) for t in P1]
        C.add(C.tally(A1,r));stats['diagonal']+=1
        if r==7 and opt_remaining:
            opt_remaining-=1
            more=C.tally(A1,8);which=[C.new() for _ in cat];C.add(more,*which)
            for k,t in enumerate(P1):
                Z=[{} for _ in range(3)];R={}
                for m,U in enumerate(t):
                    for v in range(1,16):Z[m][v]=conj(x if v>>j&1 else C.NEG(x) for j,x in enumerate(U))
                for F,y in zip(cat,which):
                    H0=[]
                    for u in F:
                        if u not in R:R[u]=conj(Z[m][u[m]] for m in range(3))
                        H0.append(R[u])
                    C.add(more,C.NEG(y),C.NEG(A1[k]),*H0)
            stats['opt7']+=1
    h=[[-1,0,1] for _ in range(3)]
    for Q in product(*h):
      if not (0 in Q and 1 in Q):continue
      # -1 means no projection in that mode, hence rank-one product's factor is nonzero.
      P=[tuple(range(7)) if b<0 else Y[b] for b in Q]
      A=[conj(act[k][m][b] for m,b in enumerate(Q) if b>=0) for k in range(n)]
      EQ={}
      for a,b in combinations(range(n),2):
        for m,p in enumerate(P):EQ[a,b,m]=equal([X[a][m][k] for k in p],[X[b][m][k] for k in p])
      for a in range(n):C.add(C.NEG(A[a]),*[A[b] for b in range(n) if b!=a]);stats['one']+=1
      for a,b in combinations(range(n),2):
        B=[C.NEG(A[a]),C.NEG(A[b])]+[A[c] for c in range(n) if c not in (a,b)]
        for m in range(3):C.add(*B,EQ[a,b,m]);stats['two']+=1
      for a,b,c in combinations(range(n),3):
        B=[C.NEG(A[t]) for t in (a,b,c)]+[A[k] for k in range(n) if k not in (a,b,c)]
        for m,w0 in combinations(range(3),2):C.add(*B,EQ[a,b,m],EQ[a,b,w0]);stats['three']+=1
      if args.four:
       EALL={(j,k):conj(EQ[j,k,m] for m in range(3)) for j,k in combinations(range(n),2)}
       for a,b,c,d in combinations(range(n),4):
        E=[C.AND(EALL[a,b],EALL[c,d]),C.AND(EALL[a,c],EALL[b,d]),C.AND(EALL[a,d],EALL[b,c])]
        E.extend(conj([EQ[a,b,m],EQ[a,c,m],EQ[a,d,m]]) for m in range(3))
        C.add(*[C.NEG(A[j]) for j in (a,b,c,d)],*[A[j] for j in range(n) if j not in (a,b,c,d)],*E)
        stats['four']+=1

    p=H/f'strassen_nested_7_n13_amalgam_type{i}_rank{n}_cuts{args.cuts}_seed{args.seed}_opt{args.opt7}_four{int(args.four)}'
    lines=[' '.join(map(str,row+[0])) for row in C.clauses]
    lines+=['x'+' '.join(map(str,([R[0] if z else -R[0]]+R[1:]+[0]))) for R,z in C.xors]
    f=p.with_suffix('.xcnf');f.write_text(f'p cnf {C.n} {len(lines)}'+chr(10)+chr(10).join(lines)+chr(10))
    bin=[x for x in (H.parent.parent/'sat-local/cms/build').rglob('cryptominisat5') if x.is_file()];assert len(bin)==1
    print(i,'amalgam',ranks,dict(stats),C.n,len(lines),flush=True)
    t0=time.monotonic()
    try:
      proc=subprocess.run([str(bin[0]),'--verb=0','--threads=1','--maxtime='+str(args.seconds),str(f)],encoding='utf-8',capture_output=True,timeout=args.seconds+25)
      o=proc.stdout+proc.stderr
    except subprocess.TimeoutExpired as e:o=(e.stdout or b'').decode() if not isinstance(e.stdout,str) else e.stdout
    p.with_suffix('.solver.log').write_text(o)
    status=True if 's SATISFIABLE' in o else False if 's UNSATISFIABLE' in o else None
    res={'type':i,'rank':n,'result':status,'diagonal_block_ranks':ranks,'model':None,'disjoint':args.disjoint}
    if status:
     L={int(x) for l in o.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
     U=[tuple(sum(1<<k for k,z in enumerate(x) if z in L) for x in t) for t in X];assert xor_words(rank1(*x,R) for x in U)==target
     U=[tuple(xor_words(j['embedding'][m][k] for k in bits(t[m])) for m in range(3)) for t in U]
     d=K[i];assert xor_words(rank1(*x,R) for x in U)==xor_words(rank1(*x,R) for x in d['terms'])
     res['model']=U;res['ambient']=[]
     for u in d['masks']:
        omit=set(bits(u));r=fast_relative(S,u,d,13)
        Q=[t for k,t in enumerate(S) if k not in omit]+[apply_fast(t,r) for t in U]
        assert len(Q)<=48 and xor_words(rank1(*x,shape) for x in Q)==goal
        st=member(system_cols(jacobian(Q,shape)),residual(Q,shape,goal))
        if st:print(i,u,'MOD4 COMPATIBLE',flush=True)
        res['ambient'].append({'mask':u,'terms_mod2':Q,'compatible_mod4':st})
    p.with_suffix('.json').write_text(json.dumps(res,separators=(',',':'))+chr(10))
    print(i,'amalgam result',status,round(time.monotonic()-t0,3),flush=True)
if __name__=='__main__':
  a=argparse.ArgumentParser();a.add_argument('--ids',type=int,nargs='*');a.add_argument('--seconds',type=int,default=300)
  a.add_argument('--cuts',type=int,default=40);a.add_argument('--rank',type=int,default=12);a.add_argument('--seed',type=int,default=741)
  a.add_argument('--disjoint',action='store_true');a.add_argument('--opt7',type=int,default=5);a.add_argument('--four',action='store_true');main(a.parse_args())
