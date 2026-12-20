"""All-short E35: simultaneous disjoint cyclic star product omissions."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import gzip,sys,json,time,subprocess,hashlib
from sympy import Matrix,eye
from install_E51_column_aggregate import normalize,write,load,read
from E35_logical_potential_merge_search import chart,compressed
from apply_E35_logical_potential_cover import add


def basis(d,S,W):
    n=2*d;I=eye(n);A=Matrix.vstack(*[(I[:,d]-I[:,d+h]).T for h in S]);G=[None]*n
    act=[];null=[];images=[]
    for h in W:
        v=I[:,d+h];z=A*v;Z=Matrix.hstack(*images,z)
        if Z.rank()>len(images):act.append(v);images.append(z)
        else:
            if images:
                x=Matrix.hstack(*images).gauss_jordan_solve(z)[0]
                v-=Matrix.hstack(*act[:len(images)])*x
            assert not any(A*v);null.append(v)
    r=len(act);assert r==A[:,[d+h for h in W]].rank()
    G[:r]=act;G[len(S):len(S)+len(null)]=null
    cols=list(range(r))+list(range(len(S),len(S)+len(null)))
    for h in S:
        if len(images)==len(S):break
        v=I[:,d+h];z=A*v
        if Matrix.hstack(*images,z).rank()>len(images):G[len(images)]=v;images.append(z)
    assert len(images)==len(S);used=[z for z in G if z is not None];free=[j for j,z in enumerate(G)if z is None]
    for w in A.nullspace():
        if not free:break
        if Matrix.hstack(*used,w).rank()>len(used):G[free.pop(0)]=w;used.append(w)
    assert all(z is not None for z in G);U=Matrix.hstack(*G);assert U.det()!=0;assert not any((A*U)[:,len(S):]);assert (A*U).rank()==len(S)
    V=U.inv()
    for h in W:assert not any(V[j,d+h]for j in range(n)if j not in cols)
    return U,cols


def archival(N,U,stem,masks):
    name=stem+'.txt.gz';h=hashlib.sha256();r=len(U)
    with gzip.GzipFile(filename=name,mode='wb',mtime=0,compresslevel=3)as z:
        class Sink:
            def write(self,q):h.update(q);z.write(q)
        f=Sink();f.write(f'FMMQ1 {N} {N} {N} {r}\n'.encode());
        for w,V in U:write(f,w,V)
    args=[]
    for k,M in enumerate(masks):args.extend(f'{k}:{i}'for i in sorted(M))
    raw=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',name,*args],text=True);V=json.loads(raw);assert V['violations']==0
    Path(stem+'.verify.log').write_text(raw);return dict(archive=name,verification=V,sha256_uncompressed=h.hexdigest())


def run(d,SS,WW,even=None):
    t0=time.monotonic();n=2*d
    assert all(set(S)<=set(W)<=set(range(d-1))for S,W in zip(SS,WW,strict=True));assert all(set(S)<=set(range(3,d-1))for S in SS)
    G=[];CC=[]
    for k in range(3):
        Z,c=basis(d,SS[k],WW[(k-1)%3]);G.append(Z);CC.append(c)
    MM=[{i*n+j for i,j in product(range(len(SS[k])),CC[(k+1)%3])}for k in range(3)]
    J=dict(shape=[n]*3,study_id=f'triple-stars-d{d}',A_holes=sorted(MM[0]),B_holes=sorted(MM[1]),C_holes=sorted(MM[2]));keys=('short_basis_G0','inner_basis_G1','long_basis_G2');J.update({key:[[str(t)for t in V]for V in Z.tolist()]for key,Z in zip(keys,G,strict=True)})
    _,T,pre,_,m=chart({'shape':[n]*3},2);_,Q,post,masks,m=chart(J,2);assert Q==T
    def terms(data):
        U={}
        for i,T0 in enumerate(zip(*data,strict=True)):
            A,B,(V,_)=T0;q,X=normalize(V)
            if A[0] and B[0] and q:U[i]=(A[0]*B[0]*q,(A[1],B[1],tuple(X)))
        return U
    F0,F1=terms(pre),terms(post);J['rank']=len(F1);omissions=[];used=set();predicted=sum(2*len(S)*len(W)for S,W in zip(SS,WW,strict=True));I={t:i for i,t in enumerate(T)}
    for k,(S,W) in enumerate(zip(SS,WW,strict=True)):
        sel=[]
        def turn(s):return s-s%3+(s-k)%3
        for h in S:
            sel.extend(('vert',(h,),turn(s))for s in (1,3))
            sel.extend(('edge',(h,j),turn(s))for j in W if j!=h for s in (0,3))
        idx={I[t]for t in sel};assert len(idx)==2*len(S)*len(W)and not(idx&used)and idx<=F0.keys(),(k,idx-F0.keys());assert not(idx&F1.keys()),(k,idx&F1.keys());used|=idx;omissions.append(sorted(idx))
    assert len(used)==predicted and len(F0)-len(F1)>=predicted
    bar='x'.join(map(str,[n]*3))+'_B-E35-THREE-DEFECT-TRIPLE-STARS-'+hashlib.sha256(json.dumps([SS,WW]).encode()).hexdigest()[:10]
    J.update(raw_rank=len(F0),guaranteed_deleted=predicted,direct_deleted=len(F0)-len(F1),row_star_labels=SS,col_labels=WW,source_indices_omitted=omissions,shared_overlap=[sum(j<len(SS[k])for j in CC[k])for k in range(3)])
    J['odd']=archival(n,list(F1.values()),bar+f'-m{len(F1)}',masks)
    U,stats=compressed(list(F1.values()));J.update(exact_common_leg_rank=len(U),exact_common_leg_rounds=stats)
    if len(U)<len(F1):J['odd_common_leg']=archival(n,U,bar+f'-common-m{len(U)}',masks)
    if even:
        def transfer(path,GG):
            W=[]
            H=[g.inv().T for g in GG]
            def sparse(X):return [tuple((i,F(t))for i,t in enumerate(V)if t)for V in X.tolist()]
            Gr,Hr=[list(map(sparse,X))for X in (GG,H)];TT=[]
            for k in range(3):
                j=(k+1)%3;TT.append([[(a*n+b,x*y)for a,x in Gr[k][i]for b,y in Hr[j][l]if a*n+b not in masks[k]]for i,l in product(range(n),repeat=2)])
            with gzip.open(path,'rt')as f:
                SZ,a=load(f);assert SZ==(n,n,n)
                for w,D in map(read,f):
                    T=[]
                    for F0,Y in zip(D,TT,strict=True):
                        R={}
                        for i,c in F0:add(R,dict(Y[i]),c)
                        q,V=normalize(R)
                        if not q:break
                        w*=q;T.append(tuple(V))
                    if len(T)==3:W.append((w,tuple(T)))
            V,c=compressed(W);return dict(source=str(path),raw=len(W),rank=len(V),savings=c),V
        E,V=transfer(Path(even),G);J.update(even_same_basis=E);E['physical']=archival(n,V,bar+f'-even-same-basis-m{len(V)}',masks)
        E,V=transfer(Path(even),[eye(n)]*3);J.update(even_native_basis=E);E['physical']=archival(n,V,bar+f'-even-native-basis-m{len(V)}',masks)
    J['seconds']=time.monotonic()-t0;Path(bar+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in (*keys,'source_indices_omitted','A_holes','B_holes','C_holes')},flush=True)
if __name__=='__main__':
    unpack=lambda s:tuple(tuple(map(int,x.split(',')))for x in s.split(':'))
    run(int(sys.argv[1]),unpack(sys.argv[2]),unpack(sys.argv[3]),sys.argv[4]if len(sys.argv)>4 else None)
