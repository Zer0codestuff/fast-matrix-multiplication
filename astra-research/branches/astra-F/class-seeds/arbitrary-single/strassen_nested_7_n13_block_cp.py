#!/usr/bin/env python3
"""Block-aware exact CP test for two 4^3 direct sums at local rank twelve."""
from pair49_n13_deep_exact_sat import *
from pair49_n12_local_fano import fast_relative,apply_fast
from types import SimpleNamespace
import argparse

def main(args):
    F=json.loads((H/'strassen_nested_7_n13_blocks.json').read_text())
    N=json.loads((H/'pair49_deep_removals_classified_n13_nested7.json').read_text())
    for d in F:
      i=d['type']
      if args.ids and i not in args.ids:continue
      A=d['blocks'];assert len(A)==2 and all(u['shape']==[4]*3 for u in A)
      R=[8,8,8];T=[tuple(v<<(4*k) for v in x) for k,u in enumerate(A) for x in u['terms']]
      # Old-term disjointness in the new basis is unnecessary here:
      # proving no factorization at all proves the strongest assertion.
      C,X,E=encode({'terms':T,'rank_type':R,'certificate':{'lower':12}},SimpleNamespace(rank=12,strong=True))
      def disj(Y):
        z=False
        for y in Y:z=C.OR(z,y)
        return z
      def conj(Y):
        z=True
        for y in Y:z=C.AND(z,y)
        return z
      def eq(U,V):
        return conj(C.NEG(C.XOR(x,y)) for x,y in zip(U,V,strict=True))
      active=[[[disj(t[m][4*b:4*b+4]) for b in range(2)] for m in range(3)] for t in X]
      EQ={}
      for u,v in combinations(range(12),2):
       for m,b in product(range(3),range(2)):
        EQ[u,v,m,b]=eq(X[u][m][4*b:4*b+4],X[v][m][4*b:4*b+4])
      for pat in product(range(2),repeat=3):
        Y=[conj(t[m][b] for m,b in enumerate(pat)) for t in active]
        if len(set(pat))==1:
            # From the exact length-five/six exclusions and witnesses
            # in strassen_nested_7_n13_block_solve.py.
            low=7 if A[pat[0]]['profile']['algebra'] else 6
            C.add(C.tally(Y,low));continue
        for j in range(12):
            C.add(C.NEG(Y[j]),*[Y[k] for k in range(12) if j!=k])
        for j,k in combinations(range(12),2):
            D=[Y[t] for t in range(12) if t!=j and t!=k]
            for m,b in enumerate(pat):
                C.add(C.NEG(Y[j]),C.NEG(Y[k]),*D,EQ[j,k,m,b])
        for j,k,l in combinations(range(12),3):
            D=[Y[t] for t in range(12) if t not in (j,k,l)]
            p=[EQ[j,k,m,b] for m,b in enumerate(pat)]
            # If exactly three nonzero rank-one summands cancel, two
            # of the three tensor factors of the first pair coincide.
            for x,y in combinations(p,2):
                C.add(C.NEG(Y[j]),C.NEG(Y[k]),C.NEG(Y[l]),*D,x,y)
      Q=H/f'strassen_nested_7_n13_block_cp_type{i}'
      lines=[' '.join(map(str,row+[0])) for row in C.clauses]
      lines+=['x'+' '.join(map(str,([R[0] if z else -R[0]]+R[1:]+[0]))) for R,z in C.xors]
      f=Q.with_suffix('.xcnf')
      f.write_text(f'p cnf {C.n} {len(lines)}'+chr(10)+chr(10).join(lines)+chr(10))
      e=[p for p in (H.parent.parent/'sat-local/cms/build').rglob('cryptominisat5') if p.is_file()]
      assert len(e)==1
      print(i,'block CP',C.n,len(lines),flush=True)
      try:
        g=subprocess.run([str(e[0]),'--verb=0','--threads=1','--maxtime='+str(args.seconds),str(f)],
                         encoding='utf-8',capture_output=True,timeout=args.seconds+25)
        o=g.stdout+g.stderr
      except subprocess.TimeoutExpired as e:
        o=(e.stdout or b'').decode() if not isinstance(e.stdout,str) else e.stdout
      Q.with_suffix('.solver.log').write_text(o)
      status=True if 's SATISFIABLE' in o else False if 's UNSATISFIABLE' in o else None
      P=None
      if status:
        S={int(x) for l in o.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0}
        P=[tuple(sum(1<<j for j,z in enumerate(u) if z in S) for u in t) for t in X]
        assert len(P)==12 and xor_words(rank1(*x,R) for x in P)==E
      Q.with_suffix('.json').write_text(json.dumps({'type':i,'rank':12,'result':status,'terms_mod2':P},separators=(',',':'))+chr(10))
      print(i,'block result',status,flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--ids',type=int,nargs='*')
    a.add_argument('--seconds',type=int,default=300)
    main(a.parse_args())
