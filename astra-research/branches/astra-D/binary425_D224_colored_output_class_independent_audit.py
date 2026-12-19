"""Independent orbit coverage and second SAT replay of the exact 17 scoped cases."""
from pathlib import Path
from itertools import product,combinations,permutations
from functools import reduce
from collections import Counter
import json,time,sys,z3
from binary425_D223_colored_structured_W_quotient_SAT import candidates
def action(row,col,a,b):
    # S columns (a,b); choose S^{-T} by dual pairing, not a stored permutation.
    L=[0,a,b,a^b]
    I=[next(y for y in range(4)if all(((L[x]&y).bit_count()%2)==((x&z).bit_count()%2)for x in range(4)))for z in range(4)]
    return tuple(sorted(L[u]for u in row)),tuple(sorted(I[w]for w in col))
def valid(r,c):
    B=[[(u&w).bit_count()%2 for w in c]for u in r]
    if all(all(q)for q in B):return False
    if len(set(r))==1:return False
    for m,n,compat in ((2,3,0),(3,2,0),(3,4,1),(4,3,1)):
        for I in combinations(range(4),m):
            for J in combinations(range(5),n):
                if (not compat or len({r[i]for i in I})==len({c[j]for j in J})==1) and all(B[i][j]==compat for i in I for j in J):return False
    for I in combinations(range(4),3):
        if len({r[i]for i in I})==1 and all(B[i][j]for i in I for j in range(5)):return False
    for J in combinations(range(5),4):
        if len({c[j]for j in J})==1 and all(B[i][j]for i in range(4)for j in J):return False
    return True
S=list(candidates());setS=set(S);assert len(S)==17 and all(valid(r,c)for r,c in S)
canon=[(r,c)for r in product((1,2,3),repeat=4)for c in product((1,2,3),repeat=5)if valid(r,c)]
# Coverage and uniqueness: independently test the GL(2) dual action plus permutations.
hits=[len({action(r,c,a,b)for a,b in permutations((1,2,3),2)}&setS) for r,c in canon]
print('orbit coverage distribution',Counter(hits),flush=True)
if not all(hits):
    print('first missing',next((r,c)for (r,c),h in zip(canon,hits)if not h),flush=True)
assert all(hits)
print('canonical orbit coverage',len(canon),'assignments',len(S),'representatives (not necessarily unique)',flush=True)
R=[]
for i in range(17):
    P=Path(f'binary425-D223-colored-structured-W-quotient-{i:02}.xcnf')
    T=P.read_text().splitlines();_,_,n,c=T[0].split();n,c=int(n),int(c)
    assert c==len(T)-1
    V=[None]+[z3.Bool('v'+str(j))for j in range(1,n+1)]
    f=lambda i: V[i] if i>0 else z3.Not(V[-i])
    Q=z3.SolverFor('QF_FD');Q.set(timeout=int(sys.argv[1])*1000)
    for l in T[1:]:
        x=l.startswith('x')
        a=list(map(int,(l[1:]if x else l).split()))
        assert a[-1]==0 and max(map(abs,a))<=n
        z=[f(i)for i in a[:-1]]
        Q.add(reduce(z3.Xor,z)if x else z3.Or(z))
    t=time.time();res=Q.check()
    print(i,str(res),round(time.time()-t,3),flush=True)
    assert res!=z3.sat
    R.append({'case':i,'status':str(res),'elapsed':time.time()-t})
Path('binary425-D224-colored-output-class-independent-audit.json').write_text(json.dumps({'color_coverage':len(canon),'distinct_orbits':len(S),'independent_solver_statuses':R},indent=2)+'\n')
