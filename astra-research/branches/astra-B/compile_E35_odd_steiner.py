"""Compile the E35 odd defect algorithms as exact three-map DAGs."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from pathlib import Path
from random import Random
import inspect,json,sys,time
from e12_circuit import Tape,TREE,N
from balanced_triangle_palette import compact,partial_forest,canon as balanced_canon,sign as balanced_sign
from evaluate_mod_fmm import live
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from E35_odd_successive_defect_completions import keys,System
from verify_odd_LITA_uniform_orbit_samples import trace,construct,ROOT,allow_gamma

def raw_module(n,fresh):
    U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True)
    U._check_dimension=lambda n:None
    if fresh:allow_gamma(U)
    return U

def rebase(n):
    return tuple([[(j,int(v)) for j,v in enumerate(r) if v] for r in X] for X in construct.odd_basis(n))

def completion(n,mask,P,Q):
    d=n//2;U=raw_module(n,True);c=U._Coordinates(n);v=U._View(c,(2,3),False);close={};sz=[n]*3
    for a in mask:
        p=(a+2)%3;sel=keys(d,p,sz[p]<n,(0,1),True);seq={}
        for f,tags in trace(U,d):
            if not any(t in sel for t in tags):continue
            for t,mat in zip(tags,f(c,(v,)*3),strict=True):
                if t not in sel:continue
                A=defaultdict(int);B=defaultdict(int)
                for h,z in mat[p].items():
                    for (i,u),(j,w) in product(P[h//n],Q[h%n]):
                        if i==sz[p]:continue
                        if j==n-1:A[i]+=u*w*z
                        else:B[i*(n-1)+j]-=u*w*z
                seq[t]=(dict((i,F(v)) for i,v in A.items() if v),dict((i,F(v)) for i,v in B.items() if v))
        H=System()
        for t in sorted(sel):assert H.add(*seq[t],t)[0]==1,t
        close[p]=H.solution(sz[p]);sz[a]-=1
    return close,sz

def explicit_completion(n,mask):
    d=n//2;L=d-1;T=n-2;c=n-1
    S=[n-int(p in mask) for p in (0,1,2)];FILL={}
    for a in mask:
        p=(a+2)%3;B=[{} for _ in range(S[p])]
        for i in range(L):
            B[i]={i*c+i:F(-1),i*c+L:F(-1)}
            if i:B[i].update({d*c+d+i:F(1),(d+i)*(c+1):F(-1)})
        B[L]={i*(c+1):F(-1) for i in range(T)};B[L][d*c+T]=F(1)
        assert sum(map(len,B))==6*d-6
        FILL[p]=B
    return FILL,S

def drops(d,mask,fresh,gamma_zero=False):
    G=set() if gamma_zero else {('edge',((2,3) if fresh else (0,1)),s) for s in (3,4,5,9,10,11)}
    for i,j in product(range(d+1),repeat=2):
        if i==j:continue
        G.update(('column',(i,j),(3*q-a)%3+3*q) for a in mask for q in (0,1))
    if not fresh:
        assert mask in ((),(0,))
        if mask:G.update({('boundary',(i,),18) for i in range(d)}|{('column',(d,j),1) for j in range(d)})
    else:
        for a in mask:
            p=(a+2)%3
            def rot(k,V,b):return k,V,b-b%3+(b+2-p)%3 if k!='boundary' else 15+(b-15+2-p)%3
            G.update(rot('edge',(0,j),k) for j in range(1,d) for k in (1,4))
            G.update(rot('vert',(0,),k) for k in (2,4))
            G.update(rot('column',(0,j),5) for j in range(1,d+1))
            G.add(rot('boundary',(0,),16))
            if a==0:G.update(rot('column',(d,j),1) for j in range(d))
    return G

@cache
def seven_cube_tree(phase):
    e=next(S for S in json.loads((HERE/'B-STEINER-ONE-CUBE-OMITTED.json').read_text()) if S['phase']==phase and S['drop']==[[4,4,4]])
    G=defaultdict(set)
    for a,b,w in e['edges']:
        a,b=tuple(a),tuple(b);G[a].add(b);G[b].add(a)
    Z=(0,0,0);P={Z};Q=[Z];L=[]
    for a in Q:
        for b in sorted(G[a]-P):
            P.add(b);Q.append(b);v,s=min((sum(s*x!=y for x,y in zip(a,b)),s) for s in (-1,1));assert v==1
            h=next(i for i in range(3) if s*a[i]!=b[i]);L.append((a,b,h,s))
    assert all(tuple(x) in P for x in e['targets']) and e['optimal_gates']==13
    return tuple(L),P

def build_map(n,p,M,FILL,P,Q,steiner,fresh,dead,tuned=False,fused=False,external=False,gamma_zero=False,project=None,ghost=None,row_ghost=False,gamma_anchor=None,metadata_K=None,column_ghost=None,balanced_cols=None,balance_drops=None,balance_exclude=None,high_balance_rows=None,balance_cube_pivots=False,seven_on=None,synthetic_column_ghost=False,metadata_diagonal=False,free_gamma=False,high_balance_arcs=None,column_aggregates=None,linear_metadata=False):
    U=raw_module(n,False);d=n//2;t0=d-2;k0=d+1
    m,z=M[p],M[(p+1)%3];phys=list(M);projections={}
    if project is not None:
        raw_proj=(project,) if isinstance(project[0],int) else tuple(project)
        for axis,kept,deleted in raw_proj:
            cuts=(deleted,) if isinstance(deleted,int) else tuple(deleted);phys[axis]-=len(cuts)
            assert cuts==tuple(sorted(set(cuts))) and kept<min(cuts) and axis not in projections
            projections[axis]=(kept,cuts)
    row_proj=projections.get(p);col_proj=projections.get((p+1)%3)
    nx,ny=phys[p],phys[(p+1)%3]
    T=Tape(nx*ny+(0 if ghost is None else ghost[0])+(len(row_proj[1])*ny if row_ghost else 0)+(len(column_ghost)*nx if column_ghost else 0)+(nx if synthetic_column_ghost else 0)+int(bool(free_gamma)))
    if synthetic_column_ghost:assert z==n-1 and p in FILL and ghost is None and not row_ghost and not column_ghost and row_proj is None
    if row_ghost:assert row_proj and ghost is None and not column_ghost
    if column_ghost:assert col_proj and set(column_ghost)<=set(col_proj[1]) and ghost is None
    def projected_atom(i,j):
        keptlive=False;omitted=None
        if row_proj:
            kept,cuts=row_proj
            omitted=cuts.index(i) if i in cuts else None
            if omitted is not None:i=kept
            i-=sum(i>j for j in cuts)
        if col_proj:
            kept,cuts=col_proj
            if j in cuts:
                return T.atom(nx*ny+column_ghost.index(j)*nx+i) if column_ghost and j in column_ghost else T.zero
            keptlive=(j==kept);j-=sum(j>i for i in cuts)
        y=T.atom(i*ny+j)
        if row_ghost and omitted is not None:y+=T.atom(nx*ny+omitted*ny+j)
        if column_ghost and keptlive:y-=sum(T.atom(nx*ny+h*nx+i) for h in range(len(column_ghost)))
        return y
    def raw(i,j):
        if i>=m:return T.zero
        if j<z:return projected_atom(i,j)
        H=FILL.get(p)
        if H is None:return T.zero
        y=sum((a*projected_atom(*divmod(x,z)) for x,a in H[i].items()),T.zero)
        return y+T.atom(nx*ny+i) if synthetic_column_ghost else y
    @cache
    def right(i,j):return sum(u*raw(i,k) for k,u in Q[j])
    @cache
    def basis(i,j):return sum((F(u,t0) if tuned else u)*right(k,j) for k,u in P[i])
    U._sum=lambda A:sum(A,T.zero)
    class Coordinates:
        def __init__(self):
            self.D=d;self.physical_N=n;self.K=k0;self.w=-t0;self.grid=1
            self.defects={b:tuple(U._sum(self.weight(k)*(self.entry(l,k,j)+self.entry(r,k,j)) for k in range(d+1)) for j in range(d+1)) for b,l,r in ((0,0,2),(3,1,3))}
            self.q=U._sum(self.entry(b,d,d) for b in range(4))/4
        def weight(self,i):return -t0 if i==d else 1
        @cache
        def row(self,i):return U._sum((1 if j<k0 else -1)*basis(i,j) for j in range(n))/t0
        @cache
        def entry(self,b,i,j):
            r,s=divmod(b,2);a=r*k0+i;h=s*k0+j
            if a==n:return T.zero
            if h==n:return self.row(a)
            return basis(a,h)*(F(-1 if s else 1,self.weight(j)))
    class View(U._View):
        def __init__(self,c):
            self.coordinates=c;self.D=d;X=c.entry;a,b=gamma_anchor or ((2,3) if fresh else (0,1))
            self.gamma=g=T.zero if gamma_zero else (X(0,a,a)+X(1,a,b)+X(2,b,a)+X(3,b,b))/3
            if free_gamma:self.gamma=g+T.atom(T.n-1);g=self.gamma
            self.a=[g-X(0,i,i) for i in range(d)];self.b=[X(3,i,i)-g for i in range(d)];s=-U._sum(self.a+self.b)/c.w
            h=X(3,d,d)-X(0,d,d)-s;l=g-4*(t0-1)*c.q-h/2-X(0,d,d)
            self.a.append(l);self.b.append(s-l);self._entries={}
            self.row_sums={b:tuple(U._sum(c.weight(k)*self.entry(b,i,k) for k in range(d+1)) for i in range(d+1)) for b in (0,3)}
            self.column_sums={b:tuple(U._sum(c.weight(k)*self.entry(b,k,i) for k in range(d+1)) for i in range(d+1)) for b in (0,3)}
        @cache
        def row_lift(self,i):return raw(i,d-1)+raw(i,n-1)
        @cache
        def col_lift(self,j):
            return raw(2*d-1,j)+self.row_lift(2*d-1)+self.a[j],raw(2*d-1,d+j)+self.b[j]+self.a[j]
        @cache
        def cell(self,i,j):
            # Exact normalization P/t,Q in ordinary rows and columns.
            a,b=self.col_lift(j);V=raw(d+i,j)+self.row_lift(d+i)+a;W=raw(d+i,d+j)+b;F0=raw(i,j)+self.row_lift(i);B0=raw(i,d+j)
            q0=F0+V;q3=V-W;q1=B0-F0-q3
            return (q0,q1,-V,q3),(-W,B0-F0,F0,B0+W),(B0-F0+W,F0+W)
        def entry(self,b,i,j):
            x=self.cell(i,j)[0][b] if fused and i<d-1 and j<d-1 else super().entry(b,i,j)
            if ghost is not None and len(ghost)>2 and ghost[2]!='triangle' and getattr(self,'shift_ready',False):
                x+=sum(a*T.atom(nx*ny+g) for g,a in ghost[1].get((b,i,j),()))
            return x
    # The source guard compares coefficient vectors, not DAG node IDs;
    # equal algebraic expressions in a Tape need not have the same ID.
    src=inspect.getsource(U._center_terms)
    src='\n'.join(l for l in src.splitlines() if not ('if a+d !=' in l or 'nine-product closing condition' in l))
    exec(src,U.__dict__)
    c=Coordinates();v=View(c);W=(v,)*3;O=[]
    v.shift_ready=True
    if ghost is not None and len(ghost)>2 and ghost[2]=='coherent':
        v.row_sums={b:tuple(U._sum(c.weight(i)*v.entry(b,j,i) for i in range(d+1)) for j in range(d+1)) for b in (0,3)}
        v.column_sums={b:tuple(U._sum(c.weight(i)*v.entry(b,i,j) for i in range(d+1)) for j in range(d+1)) for b in (0,3)}
    if tuned:
        @cache
        def offset(k,i):return 2*v.gamma-v.column_sums[k][i]
        def edge(vv,i,j):
            assert vv is v
            Y=v.entry;g=v.gamma
            a,b,c0,d0=(Y(k,i,j) for k in range(4));a1,b1,c1,d1=(Y(k,j,i) for k in range(4))
            u0,u1=Y(1,i,i)+g,Y(1,j,j)+g;e0,e1=Y(2,i,i)+g,Y(2,j,j)+g
            cd,bd,ac,ab=v.cell(i,j)[1] if fused and max(i,j)<d-1 else (c0+d0,b+d0,a+c0,a+b)
            bd1,ab1=(v.cell(j,i)[1][q] for q in (1,3)) if fused and max(i,j)<d-1 else (b1+d1,a1+b1)
            pi=b+c1-g;C=cd+e0;A=ac+e1
            return ((-cd,bd,2*d1+offset(3,i)-v.row_sums[3][j]),
                    (C,pi,bd1+A+u0),
                    (ac,2*a1+offset(0,i)-v.row_sums[0][j],ab),
                    (-A,ab1+C+u1,pi))
        U._edge_recipe=edge
        def column(c,VV):
            for i,j in product(range(d+1),repeat=2):
                if i==j:continue
                cd,ab=(v.cell(i,j)[1][k] for k in (0,3)) if fused and max(i,j)<d-1 else (v.entry(2,i,j)+v.entry(3,i,j),v.entry(0,i,j)+v.entry(1,i,j))
                R=((c.defects[0][i],ab,v.entry(2,i,j)-v.entry(2,i,i)),(-c.defects[3][i],cd,v.entry(1,i,j)-v.entry(1,i,i)))
                for rr in R:
                    for X,Y,Z in U._cyclic((rr,rr,rr)):yield c.weight(i)*X,c.weight(j)*Y,Z
        U._column_correction_terms=column
    @cache
    def Dweight(k,i,j):return c.weight(d)*v.entry(k,i,j)
    @cache
    def entry_tri(k,i,j):
        x=v.entry(k,i,j)
        if ghost is not None and (len(ghost)==2 or ghost[2]=='triangle'):
            x+=sum(a*T.atom(nx*ny+g) for g,a in ghost[1].get((k,i,j),()))
        return x
    @cache
    def arc(u,w,x,y):
        if not x:return (1 if y>0 else -1)*entry_tri(abs(y)-1,u,w)
        if not y:return (-1 if x>0 else 1)*entry_tri(abs(x)-1,u,w)
        if fused and max(u,w)<d-1:
            h=tuple(int(y==k)-int(y==-k)-int(x==k)+int(x==-k) for k in range(1,5));s=next(q for q in h if q);h=tuple(q*s for q in h)
            M=v.cell(u,w);cd,bd,ac,ab=M[1];dc,df=M[2];O={(1,1,0,0):ab,(0,1,0,1):bd,(0,1,-1,0):dc,(1,0,1,0):ac,(1,0,0,-1):df}
            assert h in O;return s*O[h]
        return (1 if y>0 else -1)*entry_tri(abs(y)-1,u,w)-(1 if x>0 else -1)*entry_tri(abs(x)-1,u,w)
    @cache
    def tree(V):
        A=tuple(zip(V,V[1:]+V[:1]));Q={(0,0,0):T.zero}
        for a,b,h,s in TREE:Q[b]=s*Q[a]+arc(*A[h],s*a[h],b[h])
        return Q
    @cache
    def seven(A):
        P,_=seven_cube_tree(p);W=tuple(zip(A,A[1:]+A[:1]));Q={(0,0,0):T.zero}
        for a,b,j,s in P:Q[b]=s*Q[a]+arc(*W[j],s*a[j],b[j])
        return Q
    @cache
    def balanced_pair(A,Q):
        return U._sum((1 if q>0 else -1)*entry_tri(abs(q)-1,u,v) for q,u,v in zip(Q,A,A[1:]+A[:1]) if q)
    @cache
    def balanced_node(A,Z,m,drop_a,drop_b):
        H=partial_forest(p,m,drop_a,drop_b,balance_cube_pivots)
        V,s,Q,j=H[Z];u,v=A[j],A[(j+1)%3];w=Z[j]
        if V is None:
            sg=balanced_sign(tuple(q if i!=j else 0 for i,q in enumerate(Z)))
            return sg*balanced_pair(A,Q)+(1 if w>0 else -1)*entry_tri(abs(w)-1,u,v)
        return s*balanced_node(A,V,m,drop_a,drop_b)+arc(u,v,s*V[j],w)
    def triangle_balanced(A,K,m):
        X=compact(K,m);Z=balanced_canon(X)
        da,db=(all(i in V for i in A) for V in balance_drops) if balance_drops else (False,False)
        H=partial_forest(p,m,da,db,balance_cube_pivots);cost=len(H)+sum(V[0] is None for V in H.values())
        if cost<15 and Z in H:return balanced_sign(X)*balanced_node(A,Z,m,da,db)
        z=1 if K[0]>0 else -1
        return z*tree(A)[tuple(z*s for s in K)]
    def tri(tag):
        k,V,b=tag;i,j,l=V
        col=3*b;a=2-b;h=1+b
        if k=='cube':D=[(col,i,j,1),(col,j,l,1),(col,l,i,1)]
        elif p==0:D=[(a,j,l,1),(h,l,i,1),(col,i,j,-1)]
        elif p==1:D=[(a,i,j,1),(h,j,l,1),(col,l,i,-1)]
        else:D=[(a,l,i,1),(h,i,j,1),(col,j,l,-1)]
        if steiner and d not in V:
            s=V.index(min(V));A=V[s:]+V[:s];Z={(u,w):e*(col+1) for col,u,w,e in D};K=tuple(Z[u,w] for u,w in zip(A,A[1:]+A[:1]));z=1 if K[0]>0 else -1
            m=tuple(3 if balanced_cols and A[(j+1)%3] in balanced_cols else 2 if ((high_balance_rows and A[j] in high_balance_rows) or (high_balance_arcs and (A[j],A[(j+1)%3]) in high_balance_arcs)) else 0 for j in range(3))
            can=any(m) and not (balance_exclude and all(i in balance_exclude for i in A))
            q=tuple(z*s for s in K)
            if can:R=triangle_balanced(A,K,m)
            elif seven_on and q!=(4,4,4) and all(j in seven_on for j in A):R=z*seven(A)[q]
            else:R=z*tree(A)[q]
        elif tuned and p==2 and not external and d in V:R=U._sum(e*Dweight(col,u,w) for col,u,w,e in D)
        else:R=U._sum(e*entry_tri(col,u,w) for col,u,w,e in D)
        if not tuned:R*=c.weight(V[p])
        return -R if p==2 and b else R
    for f,tags in trace(U,d):
        if f==U._triangle_terms:
            O.extend(tri(t).x for t in tags if t not in dead);continue
        for tag,M0 in zip(tags,f(c,W),strict=True):
            if tag in dead:continue
            k,G,slot=tag
            if k=='column' and column_aggregates and slot in column_aggregates and G[0] in column_aggregates[slot]:
                i,j=G
                if j==d:O.append(0);continue
                if (slot,p)==(2,0):
                    assert i==0 and j<d and j!=0
                    O.append((v.entry(2,0,j)-v.entry(2,0,d)).x);continue
                if (slot,p) in ((4,1),(5,0)):
                    assert i<d and j<d and i!=j
                    O.append((v.entry(1,i,j)-v.entry(1,i,d)).x);continue
            O.append(M0[p].x)
    if metadata_K is not None:
        Z={(k,i,j):v.entry(k,i,j).x for k,i,j in product(range(4),metadata_K,metadata_K) if i!=j or metadata_diagonal}
        if linear_metadata:
            assert ghost is None and not fused and all(i<d for i in metadata_K)
            for i,j in product(metadata_K,repeat=2):
                if i==j and not metadata_diagonal:continue
                Z[4,i,j]=(c.entry(0,i,j)+c.entry(2,i,j)).x
                Z[5,i,j]=(c.entry(0,i,j)+c.entry(1,i,j)+c.entry(3,j,j)-c.entry(0,j,j)).x
        return T,O,Z
    return T,O

def run(n,mask=(0,),fresh=True,trials=3,gamma_zero=False):
    tick=time.monotonic();d=n//2;t=d-2;P,Q=rebase(n)
    fill,S=explicit_completion(n,mask) if fresh else ({},[n-int(p in mask) for p in range(3)])
    dead=drops(d,mask,fresh,gamma_zero);r=raw_module(n,False).lita_odd_rank(n)+6-len(dead)
    model=[];views=[]
    for stein,tuned,fuse in ((False,False,False),(True,False,False),(True,True,False),(True,True,True)):
        J=[build_map(n,p,S,fill,P,Q,stein,fresh,dead,tuned=tuned,fused=fuse,gamma_zero=gamma_zero) for p in (0,1,2)]
        T,O=zip(*J);assert all(len(Q)==r for Q in O),(r,[len(Q) for Q in O])
        live0=[live(C,V) for C,V in J];D=[dict(Q) for G,Q in live0];adj=r-T[2].n;sc=0 if tuned else T[2].n;lin=sum(sum(C.values()) for C in D)+adj+sc
        U=dict(steiner=stein,normalized_and_deferred=tuned,fused_basis=fuse,direct=D,transposition_adjustment=adj,output_unscale=sc,linear=lin)
        model.append(U);print('compiled',n,mask,fresh,U,'sec',round(time.monotonic()-tick,2),flush=True)
        R=Random(97041+int(stein));a,b,c=S
        for _ in range(trials):
            A=[F(R.randint(-2,2)) for i in range(a*b)];B=[F(R.randint(-2,2)) for i in range(b*c)]
            u,v=(Z.evaluate(X,Y) for Z,X,Y in zip(T,(A,B),O));V=[x*y for x,y in zip(u,v)];W=T[2].transpose(V,O[2],live0[2][0]);C=[sum(A[i*b+j]*B[j*c+k] for j in range(b)) for k in range(c) for i in range(a)]
            q=W if tuned else [x/F(t**3) for x in W];assert q==C,(n,mask,stein,next((i,x,y) for i,(x,y) in enumerate(zip(q,C)) if x!=y))
        views.append(trials*a*c)
    best=min(model,key=lambda x:x['linear'])
    P0=dict(N=n,d=d,mode='improved-oblique' if fresh else 'direct',shape=S,mask=mask,gamma_zero=gamma_zero,products=r,linear_upper=best['linear'],best=best,same_family_saving=model[0]['linear']-best['linear'],steiner_alone_saving=model[0]['linear']-model[1]['linear'],
            precise_operations=model,explicit_zero_tags=len(dead),fill_ranks=[sum(bool(x) for x in q) for q in fill.values()],full_exact_output_checks=views,field='Q')
    (HERE/f'E35-ODD-STEINER-n{n}-mask{"".join(map(str,mask))}-{"zero" if gamma_zero else "fresh" if fresh else "direct"}.json').write_text(json.dumps(P0,indent=2)+'\n')
    print(P0,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2])) if len(sys.argv)>2 else (0,), '--direct' not in sys.argv,gamma_zero='--zero' in sys.argv)
