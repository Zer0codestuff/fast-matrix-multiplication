"""Compile the E35 odd defect algorithms as exact three-map DAGs."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from pathlib import Path
from random import Random
import inspect,json,sys,time
from e12_circuit import Tape,TREE,N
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

def drops(d,mask,fresh):
    G={('edge',((2,3) if fresh else (0,1)),s) for s in (3,4,5,9,10,11)}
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

def build_map(n,p,M,FILL,P,Q,steiner,fresh,dead,tuned=False):
    U=raw_module(n,False);d=n//2;t0=d-2;k0=d+1
    m,z=M[p],M[(p+1)%3];T=Tape(m*z)
    def raw(i,j):
        if i>=m:return T.zero
        if j<z:return T.atom(i*z+j)
        H=FILL.get(p)
        if H is None:return T.zero
        return sum((a*T.atom(x) for x,a in H[i].items()),T.zero)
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
            self.coordinates=c;self.D=d;X=c.entry;a,b=(2,3) if fresh else (0,1)
            self.gamma=g=(X(0,a,a)+X(1,a,b)+X(2,b,a)+X(3,b,b))/3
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
            if tuned and i<d-1 and j<d-1:return self.cell(i,j)[0][b]
            return super().entry(b,i,j)
    # The source guard compares coefficient vectors, not DAG node IDs;
    # equal algebraic expressions in a Tape need not have the same ID.
    src=inspect.getsource(U._center_terms)
    src='\n'.join(l for l in src.splitlines() if not ('if a+d !=' in l or 'nine-product closing condition' in l))
    exec(src,U.__dict__)
    c=Coordinates();v=View(c);W=(v,)*3;O=[]
    if tuned:
        @cache
        def offset(k,i):return 2*v.gamma-v.column_sums[k][i]
        def edge(vv,i,j):
            assert vv is v
            Y=v.entry;g=v.gamma
            a,b,c0,d0=(Y(k,i,j) for k in range(4));a1,b1,c1,d1=(Y(k,j,i) for k in range(4))
            u0,u1=Y(1,i,i)+g,Y(1,j,j)+g;e0,e1=Y(2,i,i)+g,Y(2,j,j)+g
            cd,bd,ac,ab=v.cell(i,j)[1] if max(i,j)<d-1 else (c0+d0,b+d0,a+c0,a+b)
            bd1,ab1=(v.cell(j,i)[1][q] for q in (1,3)) if max(i,j)<d-1 else (b1+d1,a1+b1)
            pi=b+c1-g
            return ((-cd,bd,2*d1+offset(3,i)-v.row_sums[3][j]),
                    (cd+e0,pi,bd1+ac+e1+u0),
                    (ac,2*a1+offset(0,i)-v.row_sums[0][j],ab),
                    (-ac-e1,ab1+cd+e0+u1,pi))
        U._edge_recipe=edge
        def column(c,VV):
            for i,j in product(range(d+1),repeat=2):
                if i==j:continue
                cd,ab=(v.cell(i,j)[1][k] for k in (0,3)) if max(i,j)<d-1 else (v.entry(2,i,j)+v.entry(3,i,j),v.entry(0,i,j)+v.entry(1,i,j))
                R=((c.defects[0][i],ab,v.entry(2,i,j)-v.entry(2,i,i)),(-c.defects[3][i],cd,v.entry(1,i,j)-v.entry(1,i,i)))
                for rr in R:
                    for X,Y,Z in U._cyclic((rr,rr,rr)):yield c.weight(i)*X,c.weight(j)*Y,Z
        U._column_correction_terms=column
    @cache
    def Dweight(k,i,j):return c.weight(d)*v.entry(k,i,j)
    @cache
    def arc(u,w,x,y):
        if not x:return (1 if y>0 else -1)*v.entry(abs(y)-1,u,w)
        if not y:return (-1 if x>0 else 1)*v.entry(abs(x)-1,u,w)
        if tuned and max(u,w)<d-1:
            h=tuple(int(y==k)-int(y==-k)-int(x==k)+int(x==-k) for k in range(1,5));s=next(q for q in h if q);h=tuple(q*s for q in h)
            M=v.cell(u,w);cd,bd,ac,ab=M[1];dc,df=M[2];O={(1,1,0,0):ab,(0,1,0,1):bd,(0,1,-1,0):dc,(1,0,1,0):ac,(1,0,0,-1):df}
            assert h in O;return s*O[h]
        return (1 if y>0 else -1)*v.entry(abs(y)-1,u,w)-(1 if x>0 else -1)*v.entry(abs(x)-1,u,w)
    @cache
    def tree(V):
        A=tuple(zip(V,V[1:]+V[:1]));Q={(0,0,0):T.zero}
        for a,b,h,s in TREE:Q[b]=s*Q[a]+arc(*A[h],s*a[h],b[h])
        return Q
    def tri(tag):
        k,V,b=tag;i,j,l=V
        col=3*b;a=2-b;h=1+b
        if k=='cube':D=[(col,i,j,1),(col,j,l,1),(col,l,i,1)]
        elif p==0:D=[(a,j,l,1),(h,l,i,1),(col,i,j,-1)]
        elif p==1:D=[(a,i,j,1),(h,j,l,1),(col,l,i,-1)]
        else:D=[(a,l,i,1),(h,i,j,1),(col,j,l,-1)]
        if steiner and d not in V:
            s=V.index(min(V));A=V[s:]+V[:s];Z={(u,w):e*(col+1) for col,u,w,e in D};K=tuple(Z[u,w] for u,w in zip(A,A[1:]+A[:1]));z=1 if K[0]>0 else -1
            R=z*tree(A)[tuple(z*s for s in K)]
        elif tuned and p==2 and d in V:R=U._sum(e*Dweight(col,u,w) for col,u,w,e in D)
        else:R=U._sum(e*v.entry(col,u,w) for col,u,w,e in D)
        if not tuned:R*=c.weight(V[p])
        return -R if p==2 and b else R
    for f,tags in trace(U,d):
        if f==U._triangle_terms:
            O.extend(tri(t).x for t in tags if t not in dead);continue
        for tag,M0 in zip(tags,f(c,W),strict=True):
            if tag not in dead:O.append(M0[p].x)
    return T,O

def run(n,mask=(0,),fresh=True,trials=3):
    tick=time.monotonic();d=n//2;t=d-2;P,Q=rebase(n)
    fill,S=completion(n,mask,P,Q) if fresh else ({},[n-int(p in mask) for p in range(3)])
    dead=drops(d,mask,fresh);r=raw_module(n,False).lita_odd_rank(n)+6-len(dead)
    model=[];views=[]
    for stein,tuned in ((False,False),(True,False),(True,True)):
        J=[build_map(n,p,S,fill,P,Q,stein,fresh,dead,tuned=tuned) for p in (0,1,2)]
        T,O=zip(*J);assert all(len(Q)==r for Q in O),(r,[len(Q) for Q in O])
        live0=[live(C,V) for C,V in J];D=[dict(Q) for G,Q in live0];adj=r-T[2].n;sc=0 if tuned else T[2].n;lin=sum(sum(C.values()) for C in D)+adj+sc
        U=dict(steiner=stein,normalized_and_deferred=tuned,direct=D,transposition_adjustment=adj,output_unscale=sc,linear=lin)
        model.append(U);print('compiled',n,mask,fresh,U,'sec',round(time.monotonic()-tick,2),flush=True)
        R=Random(97041+int(stein));a,b,c=S
        for _ in range(trials):
            A=[F(R.randint(-2,2)) for i in range(a*b)];B=[F(R.randint(-2,2)) for i in range(b*c)]
            u,v=(Z.evaluate(X,Y) for Z,X,Y in zip(T,(A,B),O));V=[x*y for x,y in zip(u,v)];W=T[2].transpose(V,O[2],live0[2][0]);C=[sum(A[i*b+j]*B[j*c+k] for j in range(b)) for k in range(c) for i in range(a)]
            q=W if tuned else [x/F(t**3) for x in W];assert q==C,(n,mask,stein,next((i,x,y) for i,(x,y) in enumerate(zip(q,C)) if x!=y))
        views.append(trials*a*c)
    P0=dict(N=n,d=d,mode='improved-oblique' if fresh else 'direct',shape=S,mask=mask,products=r,linear_upper=model[-1]['linear'],same_family_saving=model[0]['linear']-model[-1]['linear'],steiner_alone_saving=model[0]['linear']-model[1]['linear'],
            precise_operations=model,explicit_zero_tags=len(dead),fill_ranks=[sum(bool(x) for x in q) for q in fill.values()],full_exact_output_checks=views,field='Q')
    (HERE/f'E35-ODD-STEINER-n{n}-mask{"".join(map(str,mask))}-{"fresh" if fresh else "direct"}.json').write_text(json.dumps(P0,indent=2)+'\n')
    print(P0,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2])) if len(sys.argv)>2 else (0,), '--direct' not in sys.argv)
