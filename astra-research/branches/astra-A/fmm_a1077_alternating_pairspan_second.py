"""Use new Segre points to move to rational pair spans on another mode."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=2)
p.add_argument('--offset',type=int,default=0);p.add_argument('--width',type=int,default=4);p.add_argument('--states',type=int,default=40);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a962_joint_same_axis_group_contacts.py').read_text();exec(s[s.index("s=Path('fmm_a951"):s.index('E=json.load')])
raw=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text()
exec(raw[raw.index('def expand('):raw.index('def compact(')].replace('def expand(', 'def expand_phys('))
s=Path('fmm_a993_widthsix_joined_affine_deformations.py').read_text()
exec(s[s.index('def lift20('):s.index('def iprim(')].replace('FMM-A993-Q-full','FMM-A1077-Q-full'))
s=Path('fmm_a1051_sparse_segre_sections.py').read_text()
exec(s[s.index('def ints('):s.index('def graft(')])
def width(T,ax):
    u,v=[k for k in range(3)if k!=ax];b=len(T[0][u])*len(T[0][v])
    W=[(vec(t[u])*vec(t[v]).T).reshape(b,1)for t in T];X=sp.Matrix.hstack(*W)
    Y=sum((M*vec(t[ax]).T*sp.Rational(t[3])for M,t in zip(W,T)),sp.zeros(b,len(T[0][ax])))
    B0=mat(X);T0=B0.gauss_jordan_solve(Y)[0];C0=B0.gauss_jordan_solve(X)[0]
    return u,v,B0,T0,C0
def exchange(T,ax,extra):
    if not extra:return []
    u,v,B0,Y0,C0=width(T,ax);P=list(dict.fromkeys([(ints(t[u]),ints(t[v]))for t in T]+extra))
    D=sp.Matrix.hstack(*[(vec(x)*vec(y).T).reshape(B0.rows,1)for x,y in P])
    X=B0.gauss_jordan_solve(D)[0]
    K0=set()
    for _ in range(28):
        I0=list(range(len(P)));rng.shuffle(I0)
        if _<len(extra):
            j=P.index(extra[_]);I0=[j]+[i for i in I0 if i!=j]
        G=X[:,I0];J=list(G.rref()[1]);J=[I0[j]for j in J];key=tuple(sorted(J))
        if key in K0:continue
        K0.add(key);B=X[:,J];A=B.gauss_jordan_solve(Y0)[0];V=[]
        for i,j in enumerate(J):
            if not any(A[i,:]):continue
            t=[None]*3;t[u],t[v]=P[j];t[ax]=bt(A[i,:]);V.append(prim(t))
        yield V
E=[z for f in glob.glob('FMM-A993-widthsix-affine-deformations-offset*.json')for z in json.load(open(f))['results']if z['seed']]
dir0={(tuple(z['helpers']),z['axis']):[(tuple(u),tuple(v))for u,v in z['new_dyads']]
      for z in json.load(open('FMM-A1051-sparse-segre-sections-offset0.json'))}
out=[];win=None
for e in E[a.offset:a.offset+a.limit]:
    if time.monotonic()>deadline:break
    W=json.load(open(e['seed']));S=I+e['helpers'];J0=[list(sp.Matrix([F[k][i]for i in S]).rref()[1])for k in 'uvw']
    Z=[tuple(tuple(Q(W[k][i][j])for j in J)for k,J in zip('uvw',J0))for i in range(293,313)]
    assert expand_phys(Z)==expand_phys(compact(S));T0=tuple(prim(t)for t in Z);Y=expand(T0)
    todo=[(T0,None,[])];Seen=set();spanseen={0:set(),1:set(),2:set()};count=collections.Counter();chosen=0;best=None
    while todo and chosen<a.states and time.monotonic()<deadline:
        T,ax,history=todo.pop(0);key0=tuple(sorted(T))
        if key0 in Seen:continue
        Seen.add(key0);chosen+=1
        print("VISIT",e["helpers"],chosen,ax,history,flush=True)
        for k in (q for q in range(3)if q!=ax):
            if time.monotonic()>deadline:break
            u,v,B0,Y0,C0=width(T,k)
            if B0.cols<len(T):
                J=list(C0.rref()[1]);D=C0[:,J].gauss_jordan_solve(Y0)[0];V0=[]
                for i,j in enumerate(J):
                    if any(D[i,:]):
                        t=list(T[j][:3]);t[k]=bt(D[i,:]);V0.append(prim(t))
                assert expand(V0)==Y;win=lift20(V0,S,'paired-dependence-'+str(a.offset)+'-'+str(len(out)));break
            Q0=B0.T.rref()[0];sig=tuple(tuple(r)for r in Q0.tolist()if any(r))
            if sig in spanseen[k]:continue
            spanseen[k].add(sig);count['paired_spans']+=1
            if not history:
                extra=dir0.get((tuple(e['helpers']),k),[])
            else:
                extra,d=paired(T,k);count['sparse_dual_rank_tests']+=d.get('tested',0)
            count['new_points']+=len(extra)
            if not extra:continue
            candidates=[]
            for A0 in exchange(T,k,extra):
                assert expand(A0)==Y
                if len(A0)<20:
                    win=lift20(A0,S,'pair-exchange-'+str(a.offset)+'-'+str(len(out)));break
                state_key=tuple(sorted(A0))
                if state_key in Seen:continue
                dist=len(set(state_key)-set(T0));candidates.append((dist,A0))
                if dist>=6 and (best is None or dist>best[0]):best=(dist,A0,history+[k])
            if win:break
            candidates.sort(key=lambda t:-t[0])
            todo.extend((A0,k,history+[k])for _,A0 in candidates[:4])
        if win:break
        if len(todo)>40:todo=todo[:40]
    p=None
    if not win and best:
        p=lift20(best[1],S,'crossed-pair-seed-'+str(a.offset)+'-'+str(len(out)))
    print(e['helpers'],'states',chosen,dict(count),'best',None if best is None else best[0],p,win,flush=True)
    out.append(dict(helpers=e['helpers'],states=chosen,counts=dict(count),seed=p,history=None if best is None else best[2],witness=win))
    if win:break
with Path(f'FMM-A1077-alternating-rational-pairspan-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),'witness',win,flush=True)
