"""One fixed opposite dyad: extract the true visible coefficient from rank saturation."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=2);p.add_argument('--tag',required=True);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
D={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open('FMM-A1069-second-two-invisible-subcharts.json'))
def st(L,n):return sp.Matrix.hstack(*L)if L else sp.zeros(n,0)
def read(V):return sp.Matrix(V).applyfunc(sp.Rational)
def write(V):return [[str(x)for x in r]for r in V.tolist()]
def prim(y):
    d=math.lcm(*(int(sp.denom(x))for x in y));Y=[int(d*x)for x in y];g=math.gcd(*Y)
    return tuple(x//(g if next(x for x in Y if x)>0 else -g)for x in Y)
def mm(X,p=101):
    return np.array([[int(sp.numer(x))*pow(int(sp.denom(x))%p,-1,p)%p for x in row]for row in X.tolist()],dtype=np.int64)
def rk(X,p=101):return flint.nmod_mat((X%p).tolist(),p).rank()
def run(e):
    m=e['profile'];h=e['helpers'];E=D[tuple(h)];L=sp.Matrix(E['lines']);n=L.rows;d=L.cols
    U,V,W=[sp.Matrix([F[k][i]for i in I+h])for k in 'uvw'];U,V,W=[z[:,list(z.rref()[1])]for z in (U,V,W)]
    assert V.cols==d
    G={j:[read(B[0]),L[j,:].T,read(B[1])]for j in range(n)if m[j]for B in [e['native_bases'][str(j)]]}
    for i,b in enumerate(e['external_bases']):G[n+i]=list(map(read,b))
    assert tuple(e['external_modes'])==('visible','invisible','invisible')
    prior=json.load(open('FMM-A1078-visible-scalar-feedback-base.json'))
    for j,M in prior['final'].items():G[int(j)]=list(map(read,M))
    fixed=tuple([j for j in G if j<n and m[j]==1 and G[j][0].cols==G[j][2].cols==1]+[n,n+1]);assert len(fixed)==4 and all(G[j][0].cols==G[j][2].cols==1 for j in fixed)
    u,g,w=G[n];assert u.cols==w.cols==1
    def direct(f):return U.T*sp.diag(*(V*f))*W
    native=sp.Matrix([L[j,:].tolist()[0]for j in range(n)if m[j]])
    Q=native.nullspace();assert len(Q)==1
    B=direct(Q[0]);assert B.rank()==1
    i=next(i for i in range(u.rows)if u[i]);j=next(j for j in range(w.rows)if w[j])
    r0=B[i,j]/(u[i]*w[j]);assert B==r0*u*w.T and r0!=0
    rec={j:[] for j in fixed};eq={j:[] for j in fixed};val={j:[] for j in fixed}
    V0=json.load(open('FMM-A1074-exact-visible-scalar-removal-base.json'))[0]['constraints']
    for x in V0:eq[n].append(read(x['f']));val[n].append(sp.Rational(x['gamma']));rec[n].append(x)
    for j in fixed:
        if j==n:continue
        for f in G[j][1].T.nullspace():eq[j].append(f.T);val[j].append(sp.Rational(0));rec[j].append(dict(kind='confinement',f=write(f.T),gamma='0'))
    S=list(L.T.rref()[1]);R=L[S,:].inv()
    seen=set();fs=[]
    def add(f):
        if not any(f):return
        f=prim(f)
        if f not in seen:seen.add(f);fs.append(f)
    for cut in E['cuts']:
        t=dict(zip(cut['J'],cut['y']));f=R*sp.Matrix([t.get(i,0)for i in S]);add(f)
    for k in (3,1,2):
        K=st([G[n+i][1]for i in range(1,3)if (k>>(i-1))&1],d)
        Y=st(K.T.nullspace(),d)
        if not Y.cols:continue
        for g0 in Y.columnspace():add(g0)
        if k:
            P=L*Y;J=[j for j in range(n)if m[j] and any(P[j,:])]
            for r in range(1,min(4,Y.cols)):
              for j in itertools.combinations(J,r):
                if time.monotonic()>deadline:break
                Z=P[list(j),:]
                if Z.rank()!=r:continue
                for a0 in Z.nullspace()[:2]:add(Y*a0)
            for _ in range(60):add(Y*sp.Matrix([rng.randrange(-2,3)for x in range(Y.cols)]))
    ff=list(fs)
    for j,k in itertools.combinations(range(min(68,len(ff))),2):
        add([x+y for x,y in zip(ff[j],ff[k])]);add([x-y for x,y in zip(ff[j],ff[k])])
    zero=[]
    for j,B in G.items():
        C0=mm(B[1]);zero.append((j,C0,m[j]if j<n else 1))
    UA,VA,WA=map(mm,(U,V,W));u0,w0=mm(u),mm(w);counts=collections.Counter()
    proof=None
    seq=0;must={j:st(sp.Matrix.vstack(*eq[j]).nullspace(),d) for j in fixed}
    for v in fs:
        if time.monotonic()>deadline:break
        q=np.array([x%101 for x in v],dtype=np.int64)
        fa=sp.Matrix(v);cap=0;act=[]
        for j,g,d0 in zero:
            if not np.any((q@g)%101) and not any(fa.T*G[j][1]):continue
            if j in fixed and not any(fa.T*must[j]):
                A=sp.Matrix.vstack(*eq[j])
                if True:
                    x=A.T.gauss_jordan_solve(fa)[0]
                    if not (x.T*sp.Matrix(val[j]))[0]:continue
            cap+=d0;act.append(j)
        if cap>min(U.cols,W.cols):continue
        Z=np.einsum('t,ti,tj->ij',VA@q,UA,WA,optimize=True)%101
        r=rk(Z);counts['matrices']+=1
        if r>cap:proof=dict(kind='rank',f=write(fa.T),rank=r,cap=cap,active=act);break
        act0=[j for j in fixed if j in act]
        if r!=cap or not act0:continue
        counts['saturated_'+str(len(act0))]+=1
        M=direct(fa);J=list(M.rref()[1]);S=list(M[:,J].T.rref()[1]);assert len(J)==len(S)==r
        Up=st([G[j][0]for j in act0],U.cols);Wp=st([G[j][2]for j in act0],W.cols)
        if Up.rank()!=len(act0)or Wp.rank()!=len(act0)or M.row_join(Up).rank()!=r or M.col_join(Wp.T).rank()!=r:
            proof=dict(kind='fixed-dyads-outside',f=write(fa.T),rank=r,cap=cap,active=act,minor=[S,J]);break
        B=Wp[J,:].T*M[S,J].inv()*Up[S,:]
        if any(not B[i,i] for i in range(len(act0)))or any(B[i,j]for i in range(len(act0))for j in range(len(act0))if i!=j):
            proof=dict(kind='multi-fixed-downdate',f=write(fa.T),rank=r,cap=cap,active=act,minor=[S,J],small=write(B));break
        for i,j in enumerate(act0):
            g=1/B[i,i];row=fa.T;A=sp.Matrix.vstack(*eq[j])
            v0=dict(kind='saturated',f=write(row),cap=cap,minor=[S,J],gamma=str(g),active=act,seq=seq)
            if A.col_join(row).rank()==len(eq[j]):
                x=A.T.gauss_jordan_solve(fa)[0]
                if (x.T*sp.Matrix(val[j]))[0]!=g:
                    proof=dict(kind='scalar-inconsistent',group=j,last=v0);break
            else:
                eq[j].append(row);val[j].append(g);rec[j].append(v0);must[j]=st(sp.Matrix.vstack(*eq[j]).nullspace(),d);seq+=1
        if proof:break
    print(e['subchart'],len(fs),[(j,len(eq[j]))for j in fixed],dict(counts),proof,flush=True)
    return dict(helpers=h,profile=m,subchart=e['subchart'],visible_distribution=e['visible_distribution'],counts=dict(counts),constraints=rec,proof=proof)
out=[]
for e in [z for z in C if z['subchart']==0][:a.limit]:
    if time.monotonic()>deadline:break
    out.append(run(e))
with Path(f'FMM-A1085-four-fixed-dyads-{a.tag}.json').open('x')as f:json.dump(out,f,separators=(',',':'));f.write('\n')
print('TOTAL',len(out),sum(z['proof']is not None for z in out),flush=True)
