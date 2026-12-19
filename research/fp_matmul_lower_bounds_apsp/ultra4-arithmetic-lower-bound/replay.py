"""Exact symbolic scale compiler and independent signed-dyadic rounded replay."""
from collections import Counter
from fractions import Fraction as Q
import itertools, json, random, sys
from pathlib import Path
P=Path(__file__).resolve().parent

class Circuit:
    def __init__(self,m,n,p):
        self.shape=m,n,p
        self.na=m*n; self.nb=n*p
        self.g=[('var',j) for j in range(self.na+self.nb)]
        self.A=[list(range(i*n,i*n+n)) for i in range(m)]
        self.B=[list(range(self.na+j*p,self.na+(j+1)*p)) for j in range(n)]
        self.zero=self.add('constant',0)
    def add(self,*g):
        j=len(self.g);self.g.append(g);return j
    def lin(self,*g):return self.add('lin',g)
    def mul(self,a,b):return self.add('mul',a,b)
    def fma(self,a,b,*g):return self.add('fma',a,b,g)
    def neg(self,a):return self.lin((-1,a))
    def nprod(self):return sum(g[0] in ('mul','fma') for g in self.g)

def classical(m,n,p,use_fma):
    T=Circuit(m,n,p);O=[]
    for i,k in itertools.product(range(m),range(p)):
        if use_fma:
            z=T.zero
            for j in range(n):z=T.fma(T.A[i][j],T.B[j][k],(1,z))
        else:
            z=T.lin(*[(1,T.mul(T.A[i][j],T.B[j][k])) for j in range(n)])
        O.append(z)
    T.out=O
    return T

def strassen(sw_a,sw_b):
    T=Circuit(2,2,2)
    a,b=T.A[sw_a];c,d=T.A[1-sw_a]
    e,f=T.B[0][sw_b],T.B[0][1-sw_b]
    h,j=T.B[1][sw_b],T.B[1][1-sw_b]
    x=T.mul(T.lin((1,a),(1,d)),T.lin((1,e),(1,j)))
    y=T.mul(T.lin((1,c),(1,d)),e)
    z=T.mul(a,T.lin((1,f),(-1,j)))
    u=T.mul(d,T.lin((1,h),(-1,e)))
    v=T.mul(T.lin((1,a),(1,b)),j)
    w=T.mul(T.lin((1,c),(-1,a)),T.lin((1,e),(1,f)))
    q=T.mul(T.lin((1,b),(-1,d)),T.lin((1,h),(1,j)))
    F=[[T.lin((1,x),(1,u),(-1,v),(1,q)),T.lin((1,z),(1,v))],
       [T.lin((1,y),(1,u)),T.lin((1,x),(-1,y),(1,z),(1,w))]]
    T.out=[F[i^sw_a][k^sw_b] for i,k in itertools.product(range(2),repeat=2)]
    return T

def winograd(use_fma=False,nonlinear=False):
    T=Circuit(4,4,4);O=[]
    a,b=T.A,T.B
    ac=[[T.mul(a[i][j],a[i][j+1]) for j in (0,2)] for i in range(4)]
    bc=[[T.mul(b[j][k],b[j+1][k]) for j in (0,2)] for k in range(4)]
    for i,k in itertools.product(range(4),repeat=2):
        terms=[]
        for l,j in enumerate((0,2)):
            x=T.lin((1,a[i][j]),(1,b[j+1][k]))
            y=T.lin((1,a[i][j+1]),(1,b[j][k]))
            if use_fma:
                v=T.fma(x,y,(-1,ac[i][l]),(-1,bc[k][l]))
            else:
                r=T.mul(x,y)
                v=T.lin((1,r),(-1,ac[i][l]),(-1,bc[k][l]))
            terms.append((1,v))
        O.append(T.lin(*terms))
    if nonlinear:
        # Exact identity with a degree-three shared circuit and FMA cancellation.
        h=T.mul(a[0][0],a[0][0])
        v=T.mul(h,b[0][0])
        gone=T.fma(h,b[0][0],(-1,v))
        O[0]=T.lin((1,O[0]),(1,gone))
    T.out=O
    return T

def sum_polys(items):
    P=Counter()
    for c,a in items:
        for x,v in a.items():P[x]+=c*v
    return {x:v for x,v in P.items()if v}

def prod(a,b):
    P=Counter()
    for x,y in itertools.product(a,b):P[tuple(sorted(x+y))]+=a[x]*b[y]
    return {x:v for x,v in P.items()if v}

def combine(g,X,base,collect):
    tag=g[0]
    if tag=='var':return base[g[1]]
    if tag=='constant':return (0,{():g[1]}) if g[1]else None
    if tag=='lin':L=[(c,X[a]) for c,a in g[1]]
    else:
        a,b=X[g[1]],X[g[2]]
        L=[(1,(a[0]+b[0],prod(a[1],b[1])) if a is not None and b is not None else None)]
        if tag=='fma':L.extend((c,X[j]) for c,j in g[3])
    return collect(L)

def combine_formal(L):
    P=sum_polys((c,x[1]) for c,x in L if x is not None)
    return (0,P) if P else None

def exact_coeffs(T):
    base=[(0,{(i,):1}) for i in range(T.na+T.nb)]
    X=[]
    for g in T.g:X.append(combine(g,X,base,combine_formal))
    m,n,p=T.shape
    for v,(i,k) in zip(T.out,itertools.product(range(m),range(p))):
        assert X[v][1]=={(T.A[i][j],T.B[j][k]):1 for j in range(n)}
    return max(len(mon) for node in X if node is not None for mon in node[1])

def scale_compile(T,weights):
    grouped_polys=[]
    def select(L):
        Y={}
        for c,x in L:
            if x is not None:Y.setdefault(x[0],[]).append((c,x[1]))
        D=[(e,sum_polys(Y[e])) for e in sorted(Y)]
        grouped_polys.extend(P for e,P in D if P)
        return next(((e,P)for e,P in D if P),None)
    base=[(w,{(i,):1}) for i,w in enumerate(weights)]
    X=[];charges=Counter()
    for g in T.g:
        if g[0] in ('mul','fma'):
            a,b=X[g[1]],X[g[2]]
            if a is not None and b is not None:charges[tuple(sorted((a[0],b[0])))]+=1
        X.append(combine(g,X,base,select))
    # Verify weighted homogeneity of every monomial at every actual register.
    assert all(e==sum(weights[i]for i in w)for e,P in (x for x in X if x is not None)for w in P)
    return X,charges,grouped_polys

def poly_at(P,x):
    def mon(v):
        a=1
        for i in v:a*=x[i]
        return a
    return sum(c*mon(w) for w,c in P.items())

def odd(z):
    if not z[0]:return 0,0
    a,e=z;k=(abs(a)&-abs(a)).bit_length()-1
    return a>>k,e+k

def rounded(z,p):
    a,e=z
    if not a:return 0,0
    sg=(-1 if a<0 else 1); a=abs(a); q=max(a.bit_length()-p,0)
    n,r=divmod(a,2**q)
    return odd((sg*(n+(2*r>2**q or 2*r==2**q and n%2==1)),e+q))

def plus(values):
    V=[(a,e) for a,e in values if a]
    if not V:return 0,0
    b=min(e for a,e in V)
    return sum(a<< (e-b) for a,e in V),b

def half_normal(z):
    a,e=z
    v=Q(abs(a)*2**e) if e>=0 else Q(abs(a),2**(-e))
    assert not v or Q(1,2**14)<=v<=65504

def evaluate_numeric(T,x,weights,h,prec,check_half_range=False):
    vals=[]
    for i,g in enumerate(T.g):
        tag=g[0]
        if tag=='var':v=(x[g[1]],-h*weights[g[1]])
        elif tag=='constant':v=g[1],0
        elif tag=='lin':v=plus((c*vals[a][0],vals[a][1])for c,a in g[1])
        else:
            a,b=vals[g[1]],vals[g[2]]
            u=(a[0]*b[0],a[1]+b[1])
            v=u if tag=='mul' else plus([u]+[(c*vals[j][0],vals[j][1])for c,j in g[3]])
        if check_half_range:half_normal(v)
        w=rounded(v,prec[i])
        if check_half_range:half_normal(w)
        vals.append(w)
    return vals

def rank(A):
    A=[list(map(Q,l))for l in A]
    r=0
    for j in range(len(A[0])):
        hit=next((k for k in range(r,len(A))if A[k][j]),None)
        if hit is None:continue
        A[hit],A[r]=A[r],A[hit]
        for k in range(r+1,len(A)):
            c=A[k][j]/A[r][j]
            A[k]=[v-c*u for u,v in zip(A[r],A[k])]
        r+=1
    return r

def independent_check(T,scale,grp,symbols):
    rr=random.Random(812623);verified=0;direction=None
    for _ in range(5):
        while True:
            x=[rr.randint(-30,30)for i in scale]
            if all(poly_at(P,x)for P in grp)and all(x):break
        cap=max(abs(poly_at(P,x)).bit_length()for P in grp+[P for e,P in symbols if P])
        low=max(cap+1,12)
        for width in (0,17):
            prec=[low+rr.randint(0,width) for g in T.g]
            h=max(prec)+24
            Z=evaluate_numeric(T,x,scale,h,prec)
            E=[odd((poly_at(P,x),-h*e))if P else (0,0)for e,P in symbols]
            assert Z==E
            verified+=len(Z)
        direction=x
    return verified,direction

def certify(T):
    m,n,p=T.shape
    D=exact_coeffs(T)
    B=D+1; K=2*m*p
    results={}
    for mode,(byrow,bycol) in {
        'compact':([K+2*i for i in range(m)],[K+2*m*k+1 for k in range(p)]),
        'base-power':([B**i for i in range(m)],[B**(m+k)for k in range(p)])}.items():
        scale=[byrow[i] for i in range(m)for j in range(n)]+[bycol[k]for j in range(n)for k in range(p)]
        S,C,G=scale_compile(T,scale)
        out=[]
        for v,(i,k) in zip(T.out,itertools.product(range(m),range(p))):
            want=byrow[i]+bycol[k]
            other=[None,{}]if S[v]is None else S[v]
            Z=[[other[1].get((a,b),0)for b in (T.B[j][k]for j in range(n))]for a in T.A[i]]
            if other[0]!=want:assert not any(map(any,Z))
            z=rank(Z)
            count=C[tuple(sorted((byrow[i],bycol[k])))]
            assert z<=count
            out.append([other[0],want,z,count])
        assert sum(o[3]for o in out)<=T.nprod()
        if T.nprod()<m*n*p:assert any(o[2]<n for o in out)
        else:assert all(o[0]==o[1]and o[2]==n for o in out)
        symbols=[x if x is not None else (0,{})for x in S]
        checked,direction=independent_check(T,scale,G,symbols)
        results[mode]={'out_exponents_ranks_charges':out,'independent_register_checks':checked}
    return {'shape':list(T.shape),'operations':T.nprod(),'formal_degree':D,'base':B,
            'scales':results}

def main():
    F={'Classical 4x4 FMA':classical(4,4,4,True),
       'Classical 3x3':classical(3,3,3,False)}
    for a,b in itertools.product(range(2),repeat=2):F[f'Strassen phases {a}{b}']=strassen(a,b)
    F.update({'Winograd 4x4':winograd(),'Winograd FMA 4x4':winograd(True),
              'Winograd nonlinear decoration 4x4':winograd(True,True)})
    report={}
    for name,T in F.items():
        d=certify(T);report[name]=d
        q=d['scales']['compact']['out_exponents_ranks_charges']
        print(name,d['operations'],'products,',sum(x[2]<T.shape[1]for x in q),'deficient outputs,',
              sum(v['independent_register_checks']for v in d['scales'].values()),'signed-dyadic register checks.')
    # Common generic dyadic matrix directions for all Strassen phases. The
    # actual selected circuit may be any one of the four.
    Cs=[strassen(a,b) for a,b in itertools.product(range(2),repeat=2)]
    scale=[1,1,3,3,9,27,9,27]
    rr=random.Random(76444)
    Ss=[scale_compile(T,scale)for T in Cs]
    for _ in range(1000):
        x=[rr.randint(1,63)for i in scale]
        if not all(poly_at(P,x)for S,C,G in Ss for P in G):continue
        eps=Q(1,4*2*len(Cs)**2)
        h=61;res=[]
        for T in Cs:
            A=evaluate_numeric(T,x,scale,h,[32]*len(T.g))
            e=[]
            for g,(i,k) in zip(T.out,itertools.product(range(2),repeat=2)):
                v,w=A[g]; den=scale[T.A[i][0]]+scale[T.B[0][k]]
                q=w+h*den
                q=Q(v*(2**q))if q>=0 else Q(v,2**(-q))
                d=sum(x[T.A[i][j]]*x[T.B[j][k]]for j in range(2))
                norm=max(x[t]for t in T.A[i])*max(x[T.B[j][k]]for j in range(2))
                e.append(abs(q-d)/norm)
            res.append(max(e))
        if min(res)>eps:
            report['four-phase portfolio']={'directions':x,'h':h,'portfolio_theorem_floor':str(eps),
                'minimum_of_pathwise_maxima':str(min(res))}
            print('Common four-phase dyadic input, minimum pathwise normalized error:',f'{float(min(res)):.9g}')
            break
    else:raise AssertionError('no common example')
    # Keep the exact oracle independent of the compiled native fp16 evaluator;
    # every exact input, stored result, product and pre-round sum is normal.
    T=winograd()
    x=[1]*32; weights=[0]*16+[12]*16
    # Global scale by 32 on both inputs shifts the chosen row/column powers
    # to A=2^5 and B=2^-7. Negative weights here are only for this direct
    # numerical fixture, unrelated to the symbolic nonnegative weight proof.
    hz=1; weights=[w-5 for w in weights]
    for Y in (T,classical(4,4,4,True)):
        Z=evaluate_numeric(Y,x,weights,hz,[11]*len(Y.g),True)
        assert all(not a or -14<=abs(a).bit_length()-1+e<=15 for a,e in Z)
        assert [Z[j]for j in Y.out]==[(-1,-13)if Y is T else (1,0)]*16
    report['finite_binary16_fixture']={'winograd':[-1,-13],'classical':[1,0],'outputs':16}
    # One physical normal-range input that defeats all four row/column
    # permutations and every addition order on every chosen output.
    def all_trees(L):
        if len(L)==1:return {odd(L[0])}
        F=set()
        for mask in range(1,(1<<len(L))-1):
            A=[z for i,z in enumerate(L)if mask>>i&1]
            B=[z for i,z in enumerate(L)if not mask>>i&1]
            for a,b in itertools.product(all_trees(A),all_trees(B)):
                t=plus((a,b));half_normal(t)
                z=rounded(t,11);half_normal(z);F.add(z)
        return F
    phase_rows=[]
    for a,b in itertools.product(range(2),repeat=2):
        T=strassen(a,b);x=[-1]*8;w=[-5,-5,7,7,-5,7,-5,7]
        vals=evaluate_numeric(T,x,w,1,[11]*len(T.g),True)
        idx=3 if a==b else 1
        L=[(c*vals[j][0],vals[j][1])for c,j in T.g[T.out[idx]][1]]
        options=all_trees(L)
        want={(-1,-1),(0,0)} if a==b else {(0,0)}
        assert options==want
        phase_rows.append({'phase':[a,b],'output':idx,'values':[list(q)for q in sorted(options)]})
    report['finite_all_strassen_phases']={'shifts':w,'directions':x,'exact_output':[2048,'1/2','1/2','1/8192'],
        'uniform_local_error_floor':2,'outputs':phase_rows}
    print('All four binary16 Strassen phases and all output addition trees: common local error >=2.')
    q=P/'checks.json'
    if '--verify' in sys.argv:assert json.loads(q.read_text())==report
    else:q.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
