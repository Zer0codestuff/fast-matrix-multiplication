"""Simultaneous affine recovery for actual visible dyads on the third packet."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
import numpy as np
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--tag',required=True);p.add_argument('--limit',type=int,default=2);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json')); I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
E=next(z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if z['helpers']==[17,242,243,245,249])
H={tuple(z['profile']):z for z in json.load(open('FMM-A1039-capacity-atlas-quotients-offset2.json'))}
C=json.load(open('FMM-A1101-visible-exterior-branches-offset2.json'))
def key(z):return tuple(z['profile']),tuple(z['visible_distribution'])
P={key(z):z for f in glob.glob('FMM-A1102-third-joint-middle-direction-*.json')for z in json.load(open(f))}
h=E['helpers'];raw=I+h;L=sp.Matrix(E['lines']);n=L.rows;d=L.cols
U,V,W=[sp.Matrix([F[k][i]for i in raw])for k in 'uvw'];U,V,W=[Z[:,list(Z.rref()[1])]for Z in (U,V,W)]
assert V.cols==d
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def prim(s):
    d=math.lcm(*(int(sp.denom(x))for x in s));w=[int(x*d)for x in s];g=math.gcd(*w)
    return tuple(x//(g if next(x for x in w if x)>0 else -g)for x in w)
def mod(X,q=103):
    return np.array([[int(sp.numer(x))*pow(int(sp.denom(x))%q,-1,q)%q for x in row]for row in X.tolist()],dtype=np.int64)
def rk(Z,q=103):
    return flint.nmod_mat((Z%q).tolist(),q).rank()
def direct(f):return U.T*sp.diag(*(V*f))*W
sel=list(L.T.rref()[1]);L0=L[sel,:].inv()
D=[]
for g in E['cuts']:
    q=dict(zip(g['J'],g['y']));D.append(L0*sp.Matrix([q.get(j,0)for j in sel]))
Z=map(mod,(U,V,W));UA,VA,WA=Z
def run(e):
    m=e['profile'];G={int(k):list(map(read,v))for k,v in P[key(e)]['final'].items()}
    mode=e['external_modes'];visible=[n+j for j,k in enumerate(mode)if k=='visible']
    mark=[j for j,T in G.items()if (j>=n or m[j]==1)and T[0].cols==T[2].cols==1]
    if not set(visible)<=set(mark):return None
    basis={j:st(G[j][1].T.nullspace(),d).T for j in mark}
    eq={j:list(basis[j]) for j in []};eq={j:[basis[j][i,:]for i in range(basis[j].rows)]for j in mark};val={j:[sp.S(0)]*len(eq[j])for j in mark}
    cert=[]
    quot=[read(v)for v in H[tuple(m)]['quotient_functionals']]
    XY=st([(G[j][0]*G[j][2].T).reshape(U.cols*W.cols,1)for j in visible],U.cols*W.cols)
    assert XY.rank()==len(visible)
    for f in quot:
        c=XY.gauss_jordan_solve(direct(f).reshape(XY.rows,1))[0]
        for j,g in zip(visible,c):
            R=sp.Matrix.vstack(*eq[j])if eq[j]else sp.zeros(0,d);B=R.col_join(f.T)
            if B.rank()>R.rows:eq[j].append(f.T);val[j].append(g)
            else:assert (R.T.gauss_jordan_solve(f)[0].T*sp.Matrix(val[j]))[0]==g
            cert.append(dict(kind='quotient',group=j,f=write(f.T),gamma=str(g)))
    def refresh(j):
        A=sp.Matrix.vstack(*eq[j])if eq[j]else sp.zeros(0,d)
        K=st(A.nullspace(),d)
        Y=A.gauss_jordan_solve(sp.Matrix(val[j]))[0] if A.rows else sp.zeros(d,1)
        return K,Y.subs({v:0 for v in Y.free_symbols})
    aff={j:refresh(j)for j in mark}
    Gmod={j:mod(T[1])for j,T in G.items()}
    co=set();fs=[]
    def add(f):
        if not any(f):return
        v=prim(f)
        if v not in co:co.add(v);fs.append(v)
    for f in D:add(f)
    for row in P[key(e)]['records']:
        for w in read(row['panel']).tolist():add(w)
    for f in quot:add(f)
    E0=[G[j][1]for j in G if j>=n]
    for k in (3,2,1):
      for J in itertools.combinations(E0,k):
        B=st(J,d);Q=st(B.T.nullspace(),d)
        if not Q.cols:continue
        X=L*Q;ix=[j for j in range(n)if m[j]and any(X[j,:])]
        for f in Q.columnspace():add(f)
        for p in range(1,min(4,Q.cols)):
            for J0 in itertools.combinations(ix,p):
                M=X[list(J0),:]
                if M.rank()!=p:continue
                for J1 in M.nullspace()[:1]:add(Q*J1)
    ff=list(fs)
    for i,j in itertools.combinations(range(min(85,len(ff))),2):
        add([a+b for a,b in zip(ff[i],ff[j])]);add([a-b for a,b in zip(ff[i],ff[j])])
    stats=collections.Counter();proof=None
    for v in fs:
        if time.monotonic()>deadline:break
        q=np.array([x%103 for x in v],dtype=np.int64);f=sp.Matrix(v);act=[]
        for j,T in G.items():
            if not np.any((q@Gmod[j])%103)and not any(f.T*T[1]):continue
            if j in aff and not any(f.T*aff[j][0])and not (f.T*aff[j][1])[0]:continue
            act.append(j)
        cap=sum(m[j]if j<n else 1 for j in act)
        if cap>W.cols:continue
        X=np.einsum('t,ti,tj->ij',VA@q,UA,WA,optimize=True)%103;rank=rk(X);stats['ranks']+=1
        if rank>cap:proof=dict(kind='rank',f=write(f.T),rank=rank,cap=cap,active=act);break
        chosen=[j for j in act if j in mark]
        if rank!=cap or not chosen:continue
        stats['saturated_marked_'+str(len(chosen))]+=1
        X=direct(f);j=list(X.rref()[1]);i=list(X[:,j].T.rref()[1]);assert len(j)==len(i)==cap
        A=st([G[j][0]for j in chosen],U.cols);B=st([G[j][2]for j in chosen],W.cols)
        if A.rank()!=len(chosen)or B.rank()!=len(chosen)or X.row_join(A).rank()!=cap or X.col_join(B.T).rank()!=cap:
            proof=dict(kind='fixed-dyads-outside',f=write(f.T),cap=cap,active=act);break
        C=B[j,:].T*X[i,j].inv()*A[i,:]
        if any(not C[k,k]or any(C[k,l]for l in range(len(chosen))if l!=k)for k in range(len(chosen))):
            proof=dict(kind='coupled-inverse',f=write(f.T),minor=[i,j],cap=cap,active=act,matrix=write(C));break
        for ij,z in enumerate(chosen):
            g=1/C[ij,ij];T,Y=aff[z]
            rec=dict(kind='saturated',group=z,f=write(f.T),gamma=str(g),minor=[i,j],cap=cap,active=act)
            if not any(f.T*T):
                if (f.T*Y)[0]!=g:proof=dict(kind='affine-inconsistent',last=rec);break
            else:
                eq[z].append(f.T);val[z].append(g);aff[z]=refresh(z);cert.append(rec)
        if proof:break
    print(m,e['visible_distribution'],len(fs),dict(stats),[(j,t[0].cols)for j,t in aff.items()],proof,flush=True)
    truth0=[]
    for j in mark:
        if j>=n or aff[j][0].cols:continue
        for i,s in enumerate(raw):
            if s not in h:continue
            A0=G[j][0]*G[j][2].T;Y=aff[j][1]
            j0=next(i for i in range(d)if Y[i])
            r=V[i,j0]/Y[j0]
            if V[i,:].T==r*Y and A0==r*U[i,:].T*W[i,:]:truth0.append(s)
    return dict(helpers=h,profile=m,visible_distribution=e['visible_distribution'],counts=dict(stats),proof=proof,events=cert,
                affines={j:dict(kernel=write(k),offset=write(y),free=k.cols)for j,(k,y)in aff.items()},exact_recovered_slots=truth0)
out=[]
for e in [z for z in C if key(z)in P and not P[key(z)]['proof'] and z['visible_distribution']==[1,1]][:a.limit]:
    if time.monotonic()>deadline:break
    q=run(e)
    if q is not None:out.append(q)
with Path(f'FMM-A1107-third-affine-downdate-{a.tag}.json').open('x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),sum(bool(z['proof'])for z in out),flush=True)
