"""Binary near-isotopy exchanges. Project linearly for a conservative search; replay any witness at full size."""
from collections import defaultdict, Counter
from pathlib import Path
from itertools import product, permutations, combinations
import argparse, json, random, subprocess
import verify_tensor as V

N=(7,7,9); D=(49,63,63)
a=Path('../astra-A'); c=Path('../astra-C')
known=Path('../../../.local/ref/FastMatrixMultiplication/schemes/known')
files=[
    a/'FMM-A209-local-native-D13-Hensel-EXACT.json',
    known/'MerlijnW70_fmm_schemes/7x7x9_m314_ZT.json',
    Path('FMM-D13-313-35-dirty-Paradigma.json'),
    Path('FMM-D19-local-561-at--32.json'),
    Path('FMM-D19-local-561-at--8.json'),
    c/'7x7x9_m313_public_input_Q.txt.gz',
    c/'7x7x9_m313_A36_input_Q.txt.gz',
    known/'MerlijnW70_fmm_schemes/7x7x9_m315_ZT.json',
    known/'alpha_tensor/7x7x9_m318_Z.json',
]
def bits(x):
    while x:
        h=x&-x;yield h.bit_length()-1;x^=h

def load_all():
    ret=[]
    for f in files:
        sh,terms,_,_,_=V.read(f)
        assert sh==N
        q=[]
        for w,*v in terms:
            assert w.denominator%2
            if w.numerator%2:
                p=tuple(sum(1<<j for j,x in s if x%2) for s in v)
                if all(p):q.append(p)
        ret.append(q)
    return ret

def transforms(include_cycles=False):
    a=[(k,i,j,1) for k,n in enumerate(N) for i in range(n) for j in range(n) if i!=j]
    a += [(k,i,j,2) for k,n in enumerate(N) for i,j in combinations(range(n),2)]
    if include_cycles:
        a += [(k,i,j,f) for k,n in enumerate(N) for i,j in combinations(range(n),2) for f in (3,4)]
    return a
def mv(T,M):
    k,i,j,f=M
    n=N[(k+1)%3];p=(k-1)%3;d=N[p]
    # pre-normalized vectors from V.read retain trace indexing.
    u,v=T[k],T[p]
    x=((u>>(n*i))^(u>>(n*j)))&((1<<n)-1)
    y=sum((((v>>(t*N[k]+i))^(v>>(t*N[k]+j)))&1)<<(t*N[k]+i) for t in range(d))
    if f in (2,3):
        u^=x<<(n*i)|x<<(n*j)
        v^=y|y<<(j-i)
    if f in (1,3,4):
        if f==4:i,j=j,i
        u^=((u>>(n*j))&((1<<n)-1))<<(n*i)
        v^=sum(((v>>(t*N[k]+i))&1)<<(t*N[k]+j) for t in range(d))
    S=list(T);S[k]=u;S[p]=v;return tuple(S)

proj=[random.Random(173019).getrandbits(1)] # documentation: deterministic seed; not needed to rule out collisions.
rng=random.Random(173019);P=[rng.getrandbits(1216) for _ in range(D[0]*D[1]*D[2])]
def col(t):
    a,b,c=map(lambda x:list(bits(x)),t); z=0
    for i in a:
        for j in b:
            e=D[2]*(D[1]*i+j)
            for k in c:z^=P[e+k]
    return z
def exact(T):
    z=Counter()
    for a,b,c in T:
        for i,j,k in product(bits(a),bits(b),bits(c)):z[i,j,k]^=1
    return {k for k,v in z.items() if v}
target={(7*i+j,9*j+k,7*k+i) for i,j,k in product(*map(range,N))}
def rref_kernel(C):
    E={};K=[];pa=list(range(len(C)));size=[1]*len(C)
    def root(i):
        while pa[i]!=i:pa[i]=pa[pa[i]];i=pa[i]
        return i
    for j,c in enumerate(C):
        coeff=1<<j
        while c:
            i=c.bit_length()-1
            q=E.get(i)
            if q is None:E[i]=(c,coeff);break
            c^=q[0];coeff^=q[1]
        else:
            K.append(coeff)
            p=root(j)
            for i in bits(coeff):
                q=root(i)
                if p!=q:
                    if size[p]<size[q]:p,q=q,p
                    pa[q]=p;size[p]+=size[q]
    groups=defaultdict(list);cols=defaultdict(list)
    for z in K:groups[root(z.bit_length()-1)].append(z)
    for j in range(len(C)):cols[root(j)].append(j)
    return len(E),groups,cols

def optimize(C,b,Nmax=16):
    R,G,H=rref_kernel(C)
    s=b; lo=b.bit_count(); dims=[]
    for p,K in G.items():
        I=H[p]; rr=len(K); dims.append((len(I),rr))
        # Compress to group coordinates even in deep near-isotopy unions.
        A={j:1<<i for i,j in enumerate(I)}
        V=[sum(A[j] for j in bits(z)) for z in K]
        x=sum(A[j] for j in I if b>>j&1); y=x
        v=x.bit_count(); vv=v
        if rr<=Nmax:
            if rr<12:
                for n in range(1,1<<rr):
                    x^=V[(n&-n).bit_length()-1];w=x.bit_count()
                    if w<vv:vv=w;y=x
            else:
                l=(len(I)+63)//64
                lines=['1',str(len(I))+' '+str(rr)]+[' '.join(str(z>>(64*i)&((1<<64)-1)) for i in range(l)) for z in [x]+V]
                vv,mode=map(int,subprocess.run(['./binary312_gray.run'],input='\n'.join(lines)+'\n',text=True,stdout=subprocess.PIPE,check=True).stdout.split())
                y=x
                for i in bits(mode):y^=V[i]
                assert y.bit_count()==vv
            ll=vv
        else:
            # Rigorous weight lower: columns with identical parity masks differ by a fixed sign.
            Z=Counter(((sum(1<<i for i,g in enumerate(V) if g>>j&1)),x>>j&1) for j in range(len(I)))
            ll=Z[0,1]+sum(min(Z[g,0],Z[g,1]) for g in {g for g,_ in Z if g})
            # Find witnesses even if group too large to enumerate.
            for trial in range(3):
                for v0 in V:
                    a0=x^v0
                    if a0.bit_count()<x.bit_count():x=a0
                for i,v0 in enumerate(V):
                    for w in V[:i]:
                        z=x^v0^w
                        if z.bit_count()<x.bit_count():x=z
            vv=x.bit_count();y=x
        lo+=ll-v
        s=(s&~sum(1<<j for j in I))|sum(1<<I[j] for j in bits(y))
    return lo,s,sorted(dims,reverse=True),R

def run(opt):
    T=load_all()
    for i,t in enumerate(T):
        assert exact(t)==target,(i,files[i]);assert len(t)==len(set(t)),(i,len(t),len(set(t)))
    Q={t:col(t) for a in T for t in a}
    B=list(dict.fromkeys(t for i in opt.base for t in T[i])); S=set(B)
    seen=set(); wins=[]; tally=Counter(); wide=[]; cheap=[]
    for j in opt.transforms_from:
        for m in [None]+transforms(opt.cycles):
            P0=T[j] if m is None else [mv(t,m) for t in T[j]]
            key=frozenset(P0)
            if key in seen:continue
            seen.add(key)
            assert len(key)==len(P0)
            U=B+sorted(key-S)
            for t in U[len(B):]:
                if t not in Q:Q[t]=col(t)
            l,w,Dm,r=optimize([Q[t] for t in U],(1<<len(T[0]))-1,opt.enum)
            W=w.bit_count();tally[l,W]+=1
            z=dict(source=j,transform=m,lo=l,best=W,max_dim=max([0]+[v for u,v in Dm]),components=len(Dm),column_count=len(U),rank_projected=r)
            if len(cheap)<24 or (l,W)<(cheap[-1]['lo'],cheap[-1]['best']):
                cheap=sorted(cheap+[z],key=lambda z:(z['lo'],z['best']))[:24]
            if z['max_dim']>opt.enum:wide.append(z)
            if W<313:
                terms=[U[i] for i in bits(w)]
                if exact(terms)==target:
                    z.update(terms=terms,removed_original=[i for i in range(313) if not(w>>i&1)],new_nonoriginal=[U[i] for i in bits(w>>313)])
                    print('CANDIDATE', {k:v for k,v in z.items() if k not in ('terms','new_nonoriginal')},flush=True);wins.append(z)
                    if opt.stop:break
            if m is None or len(seen)%50==0:print('step',len(seen),z,'tally',tally,flush=True)
        if wins and opt.stop:break
    print(json.dumps(dict(baselines=[str(f) for f in files],binary_counts=list(map(len,T)),static_base=opt.base,test_sources=opt.transforms_from,cycles=opt.cycles,count=len(seen),tally=[[*k,v] for k,v in sorted(tally.items())],best=cheap,unknown_large_components=wide,verified_binary_candidates=wins),indent=2),file=opt.output.open('w'))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output',type=Path);p.add_argument('--base',nargs='+',type=int,default=[0,1,2,3,4,5,6])
    p.add_argument('--transforms-from',nargs='+',type=int,default=[0,1,2,5,7,8]);p.add_argument('--enum',type=int,default=16)
    p.add_argument('--cycles',action='store_true');p.add_argument('--stop',action='store_true');run(p.parse_args())
