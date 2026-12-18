"""Steiner-template search with universally liftable coefficients on two-vertex pivots."""
from collections import defaultdict,deque
from itertools import combinations
from pathlib import Path
import json,time,sys
from e12_cube_steiner import A as V,R,I,targets
sys.path.insert(0,str(Path('_deps').resolve()))
import z3

def run(budget=15,seconds=75):
    goal=[I[a] for a in targets(0)];root=I[(0,0,0)]
    P=[p for p in (0,1,2)]
    N=len(V);labels=[[z3.BitVec(f'M{p}_{i}',4) for i in range(N)] for p in P]
    pat=[];adj=[defaultdict(list) for _ in range(N)]
    C=z3.SolverFor('QF_FD');C.add(*(labels[p][root]==0 for p in P))
    for j,k in enumerate(goal,1):C.add(*(labels[p][k]==j for p in P))
    paid=[];E=[]
    for i,Q in enumerate(R):
        for j,c in Q:
            if j<i:continue
            u,v=V[i],V[j]
            n,s=min((sum(s*x!=y for x,y in zip(u,v)) ,s) for s in (-1,1))
            assert n==1;e=next(h for h in range(3) if v[h]!=s*u[h])
            a=z3.Bool(f'edge{i}_{j}') if c else z3.BoolVal(True)
            for p in P:
                if p!=e:C.add(z3.Implies(a,labels[p][i]==labels[p][j]))
            if c:paid.append((a,1))
            E.append((i,j,e,c,a));adj[i][j].append(a);adj[j][i].append(a)
    for t in goal:C.add(z3.Or(*(a for L in adj[t].values() for a in L)))
    C.add(z3.PbLe(paid,budget))
    time0=time.monotonic();runs=0;status='unknown';out=dict(paid_limit=budget,seconds=seconds,edges=len(E),variables=len(paid))
    seen=set()
    while (rem:=seconds-(time.monotonic()-time0))>0:
        C.set(timeout=max(5,int(rem*1000)));r=C.check();status=str(r)
        if r!=z3.sat:break
        M=C.model();G=[set() for _ in range(N)];L=[]
        for i,j,e,c,a in E:
            if not z3.is_true(M.eval(a,model_completion=True)):continue
            G[i].add(j);G[j].add(i);L.append((i,j,e,c))
        done=set();miss=0
        for g in [root,*goal]:
            if g in done:continue
            track={g};P0=[g]
            for i in P0:
                for j in G[i]-track:track.add(j);P0.append(j)
            done.update(track);h=frozenset(track)
            if g==root:rr=track;continue
            miss+=1
            if h in seen:continue
            seen.add(h)
            C.add(z3.Or(*(a for i in track for j,A in adj[i].items() if j not in track for a in A)))
        runs+=1
        if not miss:
            # Drop surplus edges by extracting a connected tree in the witness.
            S={root};Q=deque([root]);chosen=[]
            while Q:
                i=Q.popleft()
                for j in sorted(G[i]-S):S.add(j);Q.append(j);chosen.append(tuple(sorted((i,j))))
            assert set(goal)<=S;L=[(i,j,e,c) for i,j,e,c in L if (i,j) in chosen];assert sum(c for i,j,e,c in L)<=budget
            out.update(paid_gates=sum(c for i,j,e,c in L),template_edges=[(V[i],V[j],e,c) for i,j,e,c in L])
            break
        if runs%25==1:print('models',runs,'components',miss+1,'cuts',len(seen),flush=True)
    if status=='sat' and 'template_edges' not in out:status='bounded-no-witness'
    out.update(status=status,models=runs,component_cuts=len(seen),elapsed=time.monotonic()-time0)
    print({k:v for k,v in out.items() if k!='template_edges'},flush=True)
    Path(f'E12-CUBE-AFFINE2-SAT-{budget}.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
