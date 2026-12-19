"""Exact global mixed-axis one-factor-per-product F2 moves with a dead-slot constraint."""
from pathlib import Path
from itertools import product,combinations
import argparse,json,subprocess,time,collections,numpy as np
from fmm_a293_full_fixed_axis_binary_factor_fiber import bits
from fmm_a288_independent_binary_pair_fiber_audit import inds

def main():
 p=argparse.ArgumentParser();p.add_argument('seed',type=Path);p.add_argument('out',type=Path);p.add_argument('--seconds',type=int,default=60);a=p.parse_args();Z=json.loads(a.seed.read_bytes());T=[np.array(Z[k],dtype=np.int64)&1 for k in 'uvw'];R=Z['m'];dim=[w.shape[1]for w in T];L=sum(dim);N=L*R;off=[0,dim[0],dim[0]+dim[1]];D=[[np.flatnonzero(v).tolist()for v in w]for w in T];assert all(p for q in D for p in q);start=time.monotonic();
 factors=lambda r,k:[1+L*r+off[k]+i for i in range(dim[k])]
 eq=[[]for _ in range(dim[0]*dim[1]*dim[2])]
 for r in range(R):
    for k in range(3):
       u,v=(k+1)%3,(k+2)%3;F=factors(r,k)
       for i,j,z in product(D[u][r],D[v][r],range(dim[k])):
          t=[None]*3;t[k]=z;t[u]=i;t[v]=j;x=(t[0]*dim[1]+t[1])*dim[2]+t[2];eq[x].append(F[z]);
 P=list(range(N+1));
 def find(x):
    while x!=P[x]:P[x]=P[P[x]];x=P[x]
    return x
 def join(a,b):
    r,s=sorted((find(a),find(b)));
    if r==s:return False
    P[s]=r;return True
 def reduce(U):
    S=set();
    for a in U:
       b=find(a)
       if not b:continue
       if b in S:S.remove(b)
       else:S.add(b)
    return sorted(S)
 Q=[r for r in eq if r];initial=len(Q);passes=[]
 for iteration in range(45):
    changed=0;K=[]
    for U in Q:
       V=reduce(U)
       if len(V)==1:changed+=join(V[0],0)
       elif len(V)==2:changed+=join(*V)
       elif V:K.append(V)
    contradictory=0
    for r in range(R):
       F=[set(find(x)for x in factors(r,k))-{0}for k in range(3)]
       for a0,b in combinations(F,2):
          for z in a0&b:contradictory+=join(z,0)
    changed+=contradictory;Q=K;pass0=dict(step=iteration,changes=changed,forced_zero_by_axis=contradictory,rows=len(Q),elapsed=time.monotonic()-start);passes.append(pass0);print(pass0,flush=True)
    if not changed:break
 Q=[V for X in Q if (V:=reduce(X))];I=sorted({find(i)for i in range(1,N+1)}-{0});M={i:j for j,i in enumerate(I,1)};n=len(M);CN=[];erase=[];slots=[]
 def var():
    nonlocal n
    n+=1;return n
 for r in range(R):
    colours=[];valid=[]
    for k in range(3):
       V=[M.get(find(x),0)for x in factors(r,k)];W=sorted(set(V)-{0});
       if not W:continue
       c=var();colours.append(c);CN.extend([[-j,c]for j in W]);
       plus={V[j]for j in D[k][r]};minus={V[j]for j in range(len(V))if j not in set(D[k][r])}-{0};
       if 0 in plus or plus&minus:continue
       d=var();erase.append(d);valid.append((k,d));CN.append([-d,c]);CN.extend([[-d,j]for j in plus]);CN.extend([[-d,-j]for j in minus]);
    CN.extend([[-c,-k]for c,k in combinations(colours,2)])
    if valid:slots.append([r,valid])
 out=a.out.with_suffix('.xcnf');
 with out.open('x') as q:
    print('p cnf',n,len(Q)+len(CN)+1,file=q)
    for C in CN:print(*C,0,file=q)
    print(*erase,0,file=q)
    for U in Q:print('x'+str(-M[U[0]]),*[M[i]for i in U[1:]],0,file=q)
 print(dict(full_vars=N,initial_rows=initial,active_roots=len(M),xors=len(Q),cnf=len(CN)+1,slots_capable=len(slots),erase_flags=len(erase),model_vars=n,elapsed=time.monotonic()-start),flush=True)
 left=max(2,a.seconds-(time.monotonic()-start));exe='../astra-F/sat-local/cms/build/cryptominisat5'
 try:r=subprocess.run([exe,'--maxtime',str(int(left)),'--verb','0',str(out)],capture_output=True,text=True,timeout=left+5)
 except subprocess.TimeoutExpired:r=None
 status=None;answer=None
 if r is not None:
    out.with_suffix('.log').open('x').write(r.stdout+r.stderr);status={10:'sat',20:'unsat'}.get(r.returncode,'unknown');
    if status=='sat':
       V={int(x)for l in r.stdout.splitlines()if l.startswith('v ')for x in l.split()[1:]if int(x)>0};X=[w.copy()for w in T];edit=[];killed=[]
       for s in range(R):
          g=[]
          for k in range(3):
             i=[i for i,x in enumerate(factors(s,k))if M.get(find(x),0)in V];
             if i:X[k][s,i]^=1;g.append(k)
          assert len(g)<=1
          if g:edit.append([s,g[0]])
       Y=np.einsum('ri,rj,rk->ijk',*X,optimize=False)&1;U=np.einsum('ri,rj,rk->ijk',*T,optimize=False)&1;assert np.array_equal(Y,U)
       ids=np.flatnonzero(np.any(X[0],axis=1)&np.any(X[1],axis=1)&np.any(X[2],axis=1));assert len(ids)<R;killed=[i for i in range(R)if i not in ids];f=a.out.with_name(a.out.stem+'-BINARY-RANK312.json');
       with f.open('x')as q:json.dump(dict(n=Z['n'],m=len(ids),**{k:w[ids].tolist()for k,w in zip('uvw',X)}),q,separators=(',',':'));q.write('\n')
       answer=dict(path=str(f),rank=len(ids),killed=killed,edited=edit)
 with a.out.open('x') as q:json.dump(dict(source=str(a.seed),variables_initial=N,initial_tensor_rows=initial,preprocessing_passes=passes,model_variables=n,active_roots=len(M),xor_equations=len(Q),cnf_clauses=len(CN)+1,all_potential_erasures=slots,status=status,answer=answer,scope='Complete F2 search for moving at most one factor of each original slot by any amount and zeroing at least one original slot. Each possible move preserves full tensor exactly by the sum of first derivatives, with no quadratic or cubic term (support is one mode per slot). XOR and repeated-axis preprocessing only uses logically necessary equalities.'),q,indent=2);q.write('\n')
 print(dict(status=status,answer=answer,elapsed=time.monotonic()-start),flush=True)
if __name__=='__main__':main()
