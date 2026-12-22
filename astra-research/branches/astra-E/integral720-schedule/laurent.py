#!/usr/bin/env python3
"""Move each common Laurent denominator into its local decoder using unit norms."""
from build import *
from structure import forest,split_bank,logical_cache
import argparse

J=json.loads(S720.read_bytes());T=[np.array(x,dtype=np.int64)for x in J['companions']]
Ti=[np.rint(np.linalg.inv(m)).astype('int64')for m in T]
Ui=[np.rint(np.linalg.inv(m-np.eye(len(m),dtype=np.int64))).astype('int64')for m in T]
assert all((m@n==np.eye(len(m))).all() and ((m-np.eye(len(m),dtype=np.int64))@o==np.eye(len(m))).all() for m,n,o in zip(T,Ti,Ui))
Slots=json.loads(LIVE.read_bytes())['slot_factors']
def mp(j,i):
    a,b=T[j],Ti[j];return np.linalg.matrix_power(a if i>=0 else b,abs(i))
def tp(j,i):
    a,b=T[j]-np.eye(len(T[j]),dtype=np.int64),Ui[j];return np.linalg.matrix_power(a if i>=0 else b,abs(i))
def operator(a,exp,den):
    b=(a+1)%3
    L=mp(a,exp[a])@tp(a,-den[2*a+1])@mp(a,-den[2*a])
    M=mp(b,exp[b])@tp(b,-den[2*b+1])@mp(b,-den[2*b])
    if a==2:return np.kron(M.T,L)
    return np.kron(L,M.T)
def poles(a,slot):
    v={tuple(e)for e,m in slot if m}
    assert len(v)==1
    return next(iter(v))
def dirs(a):
    b=(a+1)%3
    return (2*a,2*a+1,2*b,2*b+1)
def masks(a,kind,j):
    poles0=poles(a,Slots[j][a])
    if kind=='cleared':return poles0
    if kind=='zero':return (0,)*6
    m=[0]*6; ds=dirs(a)
    for i,d in enumerate(ds):m[d]=poles0[d] if int(kind)&(1<<i) else 0
    return tuple(m)
def pack(P,a,kind,variant=None):
    out=[]
    for j,(W,Q) in enumerate(P):
        d=masks(a,kind,j)
        Y=operator(a,[0]*3,tuple(-u for u in d))
        Z=operator(a,[0]*3,d)
        assert np.array_equal(Y@Z,np.eye(len(Z)))
        U,V=Y@W,Q@Z
        if variant:U,V,_=basis(U,V,*variant)
        out.append((U,V))
    return out

def macro(a,method,Dcrop=None,algorithm='forward'):
    r,q=BLOCKS[a];n=SIZE[a]; L=r*q
    key={};X=[];Y=[]
    def item(coeff):
        cv=tuple(coeff.items())
        if cv not in key:
            key[cv]=len(X);X.append(coeff)
        return key[cv]
    for j,slot in enumerate(Slots):
        s=slot[a];e=poles(a,s)
        buckets={}
        for i,(_,entries) in enumerate(s):
            if a==2:i=i//4+(i%4)*4
            if method=='monomial':
                for z,w in entries:
                    z=tuple(z);buckets.setdefault(((z,1),),{})[i]=w
            elif entries:
                sc=math.gcd(*(w for z,w in entries))*(1 if entries[0][1]>0 else -1)
                z=tuple((tuple(z),w//sc)for z,w in entries)
                buckets.setdefault(z,{})[i]=sc
        Y.append([(item(M),sum((w*operator(a,z,[0]*6 if Dcrop else e)for z,w in pol)))for pol,M in sorted(buckets.items())])
    if algorithm=='forest': Q=forest(X,16)
    elif algorithm=='trans':Q=reverse(cse(transpose_rows(X,16),len(X),2,2,normalize=2))
    else:Q=cse(X,16,2,2,normalize=2)
    T0=Tape(n);ww=[[]for _ in range(len(X))]
    for u,v in itertools.product(range(r),range(q)):
        ids=[0]+[(r*i+u)*4*q+q*j+v+1 for i,j in itertools.product(range(4),repeat=2)]
        def vi(w):return ids[abs(w)] if w>=0 else -ids[-w]
        for x,y in Q['gates']:ids.append(T0.add(vi(x),vi(y)))
        for j,k in enumerate(Q['outputs']):ww[j].append(vi(k))
    p=T0.prune(sum(ww,[]))
    M=[]
    for j,ops in enumerate(Y):
        E=(np.array(J['inner_recipe'][a],dtype=np.int64).reshape(15,L)
            @ (operator(a,[0]*3,poles(a,Slots[j][a])) if Dcrop else np.eye(L,dtype=np.int64)))
        for k in range(15):
            Z={}
            for s,V in ops:
                for ix,c in enumerate(E[k]@V):
                    c=int(c)
                    if c:Z[L*s+ix]=Z.get(L*s+ix,0)+c
            M.append({i:c for i,c in Z.items()if c})
    q=cse(M,len(X)*L,2,2,normalize=2)
    return multiply_tapes(p,q),[len(p['gates']),len(q['gates']),len(X)]

def main():
    arg=argparse.ArgumentParser();arg.add_argument('--leg',type=int,default=-1);opts=arg.parse_args()
    A=load(720)
    P0=local_source_720();factor_validate(P0,A)
    out={}
    for i,(V,n,(r,q)) in enumerate(zip(A,SIZE,BLOCKS)):
        if opts.leg not in (-1,i):continue
        C=rows(V);want=transpose_rows(C,n)if i==2 else C
        cands=[]
        def add(T,msg,rev=False):
            if i==2 and rev:T=reverse(T)
            validate(T,want);cands.append((len(T['gates']),T,msg));print(i,len(T['gates']),msg,flush=True)
        for tag in ('flat','local-bases','structural'):
            f=HERE/f'{tag}-720.json'
            if f.exists():add(json.loads(f.read_text())['stages'][i],[tag])
        for method,clear,direct in itertools.product(['monomial','projective'],[False,True],['forward','trans','forest']):
            T0,lc=macro(i,method,clear,direct)
            add(T0,['macro',method,clear,direct,*lc],True)
        allk={'cleared':tuple(masks(i,'cleared',j)for j in range(48))}
        for k in range(16):
            p=tuple(masks(i,str(k),j)for j in range(48))
            if p not in allk.values():allk[str(k)]=p
        for k in allk:
            for variant in (None,(1,1,1),(1,3,2)):
                E=pack(P0[i],i,k,variant)
                X,Y=prepare(E);Y=cse(Y,len(X),2,2,normalize=2)
                for orient in ('trans','forest'):
                    Q=transpose_rows(X,n)
                    T0=reverse(cse(Q,len(X),2,2,normalize=2) if orient=='trans'else forest(Q,len(X)))
                    add(multiply_tapes(T0,Y),['shared Laurent denominator',k,variant,orient],True)
        z,c=logical_cache(720,i,cands,{},'laurent');out[i]=z
    if len(out)==3:save(720,[out[i] for i in range(3)],dict(name='laurent'))
if __name__=='__main__':main()
