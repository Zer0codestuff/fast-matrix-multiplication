"""Complete physical replay of half-color directed trace and 8-per-edge update."""
import argparse,json,gzip
from collections import defaultdict
from pathlib import Path
from itertools import product, permutations
from fractions import Fraction as F
from E35_odd_Cstar_ferrers_exact import run as source,verify
from certify_E35_Cstar_nonlocal_bulk import Q,solve,sides
from install_E51_column_aggregate import normalize,norm,load,read

def lin(*V):
    A=defaultdict(F)
    for c,u in V:
        if c:
            for i,v in u.items():A[i]+=c*v
    return {i:v for i,v in A.items()if v}
def term(V,W=1):
    if not W or not all(V):return None
    R=[normalize(A)for A in V]
    return (W*R[0][0]*R[1][0]*R[2][0],tuple(tuple(X)for c,X in R))
def factor_dict(u):return dict(u)
def update_edge(W,pl,F0,F1,B):
    # B is the new varying factor. F0/F1 correspond to the same fixed
    # pair as the original recipient up to an exact nonzero scalar.
    w,U=W;q=1
    U=list(U)
    for i,Z in zip(pl,(F0,F1),strict=True):
        a,b=normalize(Z);v,w0=norm(b);V,c=norm(U[i]);assert v==V,(i,v,V)
        q*=a*w0/c
    k=3-pl[0]-pl[1];U[k]=lin((w,dict(U[k])),(q,B))
    V=[dict(L)for L in U]
    return term(V)

def dual_sides(phase,k):
    U,V=sides(phase,k)
    def proj(W):
        R=defaultdict(int)
        for k,c in W.items():R[k%2]+=c if k<2 else -c
        return {k:c for k,c in R.items() if c}
    if phase==0:U=proj(U)
    if phase==2:V=proj(V)
    return U,V

DUAL_SAME={
 (0,0,1):-1,(0,1,1):-1,(0,3,1):1,(0,4,1):1,
 (2,2,0):1,(2,2,1):1,(2,5,0):-1,(2,5,1):-1,
}


def replay(d,widths,paired_first=None,dual=False,inner_lita=False):
    s=len(widths)-1
    D=source(d,s,anchors=((2,3),(d-1,3),(2,3)),one_defect=True,c_only=True,cohort=True,stair=widths,stair_paired_first=paired_first,return_tapes=True,return_metadata=True,joint_A=dual)
    S=D['shape'];M=D['physical_masks'];raw=D['raw_terms'];tag=D['raw_lineages'];Y=D['arc_metadata'];A0=D['source'];E={tuple(e)for e in A0['arcs']};V=A0['cutset'];F0=[(i,j,k)for i,j,k in permutations(V,3)if i<j and i<k and {(i,j),(j,k),(k,i)}<=E]
    E={e for W in F0 for e in zip(W,W[1:]+W[:1])}
    G={e:tuple(k for k in V if k not in e and (e[1],k) in E and (k,e[0]) in E)for e in E}
    def y(a,k,i,j):return Y[a][k,i,j]
    for i,j in E:
        assert not lin((1,y(2,0,i,j)),(1,y(2,2,i,j)))
        assert not lin((1,y(2,1,i,j)),(1,y(2,3,i,j)))
        if dual:
            assert not lin((1,y(0,0,i,j)),(1,y(0,2,i,j)))
            assert not lin((1,y(0,1,i,j)),(1,y(0,3,i,j)))
    bad=set()
    for W in F0:
        for i in range(3):
            C0=W[i:]+W[:i]
            for b in (0,1):
                bad.add(('tri',C0,b))
                if i==0:
                    K0=tuple(sorted(C0,reverse=C0[1]>C0[2]));bad.add(('cube',K0,b))
    # Interpret each cyclic assignment separately as elementary terms
    # here, while the actual theorem swaps in any exact MM hierarchy.
    core=[]
    source_rank=0
    if inner_lita:
        from compile_E35_odd_steiner import construct,ROOT
        m=len(V);assert m>=8 and m%2==0
        mod=construct.read_lita(ROOT/'.local/ref/lita.py');I=construct.square(mod,m);source_rank=I.rank
        p=Path(f'{m}x{m}x{m}_m{source_rank}_Q_B-CSTAR-HALF-COLOUR-INNER-LITA.txt.gz')
        if not p.exists():I.write(p)
        with gzip.open(p,'rt')as f:Sq,r=load(f);U=list(map(read,f));assert Sq==(m,m,m) and r==I.rank
        for a,b in ((0,b)for b in range(2))if dual else product(range(2),repeat=2):
            A=[];B=[];C=[]
            for i,j in product(V,repeat=2):
                live=(i,j)in E
                A.append(y(0,2*a+b,i,j)if live else {})
                B.append(lin((1,y(1,2*b,i,j)),(1,y(1,2*b+1,i,j)))if live else {})
                C.append((lin((1,y(2,0,i,j)),(1,y(2,1,i,j)))if dual else y(2,a,i,j))if live else {})
            for z,ABC in U:
                forms=tuple(lin(*[(c,W[j])for j,c in W0])for W,W0 in zip((A,B,C),ABC,strict=True))
                R=term(forms,z*(-1)**(a+b))
                if R:core.append(R)
    else:
        for i,j,k in permutations(V,3):
            if not {(i,j),(j,k),(k,i)}<=E:continue
            for a,b in ((0,b)for b in range(2)) if dual else product(range(2),repeat=2):
                X=lin((1,y(2,0,k,i)),(1,y(2,1,k,i)))if dual else y(2,a,k,i)
                R=term((y(0,2*a+b,i,j),lin((1,y(1,2*b,j,k)),(1,y(1,2*b+1,j,k))),X),(-1)**(a+b))
                if R:core.append(R)
    same0,_=solve();same=DUAL_SAME if dual else {tuple(k):F(v)for k,v in same0};edge_edits={};reb=[];forgone=[]
    for i,j in sorted(E):
      for phase in range(3):
        h,p=(phase+1)%3,(phase+2)%3
        W1,W2=(Z for Z in Q['two_rebate_output_matrices'])
        F1={}
        for k in range(6):
            if dual:
                if phase==1 or (phase==0 and k%3==2) or (phase==2 and k%3!=2):continue
            elif (phase==0 and k%3==2) or (phase==1 and k%3!=2):continue
            u,v=(dual_sides if dual else sides)(phase,k);U=lin(*[(c,y(phase,b,i,j))for b,c in u.items()]);V0=lin(*[(c,y(h,b,i,j))for b,c in v.items()])
            B=lin(*[(a,y(p,b,j,x))for x in G[i,j]for b,a in enumerate(W1[k])],*[(a,y(p,b,x,i))for x in G[i,j]for b,a in enumerate(W2[k])],*[(len(G[i,j])*same.get((phase,k,b),0),y(p,b,i,j))for b in range(2 if p==2 or (dual and p==0) else 4)])
            F1[k]=U,V0,B
        for k in sorted(F1):
            U,V0,B=F1[k]
            if (phase==0 or (not dual and phase==2)) and k%3==1:continue
            if (phase==0 or (not dual and phase==2)) and k%3==0:
                U1,V1,B1=F1[k+1]
                native={(0,0):8,(0,3):0,(2,0):6,(2,3):1}[phase,k]
                I=tag.get(('edge',(i,j),native))
                Z=[{}, {}, {}]
                U=lin((1,U),(1,U1));assert V0==V1
                Z[phase],Z[h],Z[p]=U,V0,B1
                if U and V0 and B1:
                    if I is None:
                        R=term(Z)
                        if R:reb.append(R)
                        forgone.append((i,j,native))
                    else:edge_edits[I[0]]=update_edge(raw[I[0]],(phase,h),U,V0,B1)
                U,V0,B=F1[k];B=lin((1,B),(-1,B1))
            Z=[{}, {}, {}];Z[phase],Z[h],Z[p]=U,V0,B
            R=term(Z)
            if R:reb.append(R)
    rem={tag[g][0]for g in bad if g in tag}
    assert not rem & edge_edits.keys()
    X=[edge_edits.get(i,R)for i,R in enumerate(raw)if i not in rem];X=[R for R in X if R];V0=[*X,*core,*reb];r=len(V0)
    stem='x'.join(map(str,S))+f'_m{r}_Q_B-E35-CSTAR-HALF-COLOUR-NONLOCAL-GRAPH-profile'+'-'.join(map(str,widths))+('-dual'if dual else '')+('-LITA-inner'if inner_lita else '')
    out=verify(S,V0,stem,M)
    J=dict(shape=S,native_unmerged=len(raw),baseline_local_face=A0['rank'],rank=r,removed_angular=len(rem),orientation_count=len(F0),directed_edge_count=len(E),explicit_graph=sorted(E),orientations=F0,edge_updates=len(edge_edits),additional_rebates=len(reb),recipient_unavailable=forgone,core_inner_rank=source_rank,actual_core=len(core),archive=out,holes=[sorted(z) for z in M],scope=('all physical Brent with exact even LITA inner core, same masked chart comparator; no unmasked claim' if inner_lita else 'independent all physical Brent on finite graph; elementary core here deliberately exact, not priced optimized inner leaf'))
    Path(stem+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('explicit_graph','orientations')},flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('d',type=int);p.add_argument('profile');p.add_argument('--paired-first',type=int);p.add_argument('--dual',action='store_true');p.add_argument('--inner-lita',action='store_true');q=p.parse_args()
    replay(q.d,tuple(map(int,q.profile.split(','))),q.paired_first,q.dual,q.inner_lita)
