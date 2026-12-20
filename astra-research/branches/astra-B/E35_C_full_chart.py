"""Canonical full paired-row/column chart, also including the special real name L."""
from pathlib import Path
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import gcd,lcm
from sympy import Matrix
import gzip,sys,json,hashlib,time,subprocess
from install_E51_column_aggregate import load,read,normalize,write
HERE=Path(__file__).resolve().parent

def chart(d):
 L=d-1;X=2*d
 alpha=[((i,1),(L,1))for i in range(L)]+[((L,1),)]
 lamb=[((d+i,1),)for i in range(L)]+[tuple((d+i,-1 if i<L else 1)for i in range(d))]
 right=alpha+lamb
 ell=[((d,1),(d+i,-1))for i in range(1,L)]+[((d,1),)]
 up=[((i,1),)for i in range(L)]+[tuple((i,-1 if i<L else 1)for i in range(d))]
 left=[((X,1),)]+ell+up+[((X-1,1),)]
 def columns(R):return [list(map(F,C))for C in zip(*[tuple(dict(U).get(i,0)for i in range(len(R)))for U in R])]
 # Both lists are bases of *native factors*: C's left factors
 # change by inverse transpose, its right factors by inverse.
 C=columns(right);Q=columns(left)
 def mi(M):return [[F(x)for x in r]for r in Matrix(M).inv().tolist()]
 H0=mi(C);G0=C
 G2=list(map(list,zip(*mi(Q))));H2=list(map(list,zip(*Q)))
 assert abs(Matrix(G0).det())==abs(Matrix(G2).det())==1
 return G0,G2,H0,H2

def transform_source(src):
 p=Path(src)
 with gzip.open(p,'rt')as f:S,r=load(f);U=tuple(map(read,f));assert len(U)==r
 a,b,c=S;d=a//2;assert a==2*d and c==a+1 and b in (a,c)
 G0,G2,H0,H2=chart(d);I=[[int(i==j)for j in range(b)]for i in range(b)]
 def sparse(M):return [tuple((i,x.numerator)for i,v in enumerate(R)if v and (x:=F(v)).denominator==1)for R in M]
 G=list(map(sparse,(G0,I,G2)));H=list(map(sparse,(tuple(zip(*H0)),I,tuple(zip(*H2)))))
 @cache
 def tran(k,T):
    z=(k+1)%3;Z=defaultdict(int)
    for pos,u in T:
        i,j=divmod(pos,S[z]);
        for p,v in G[k][i]:
            for q,w in H[z][j]:Z[p*S[z]+q]+=u*v*w
    return tuple(sorted((i,x)for i,x in Z.items()if x))
 T=[(w,tuple(tran(k,V)for k,V in enumerate(W)))for w,W in U];assert all(all(R)for _,R in T)
 return S,r,T,(G0,I,G2)

def mask_doc(target):
 p=Path(target);J=json.loads(p.read_text())
 if 'C_holes' not in J and J.get('target_certificate'):
    return mask_doc(p.with_name(J['target_certificate']))
 assert 'C_holes' in J
 return J

def rearrange(src,target,cert,materialize=True):
 p=Path(src);P=mask_doc(target);K=json.loads(Path(cert).read_text())
 A,B,C=[frozenset(P.get(k+'_holes',[]))for k in 'ABC'];assert not A
 S,r,U,G=transform_source(src);a,b,c=S
 O=tuple(K['order_short']);Q=tuple(K['order_long']);R=list(range(b));assert sorted(O)==list(range(a))and sorted(Q)==list(range(c))
 pos=[[V.index(i)for i in range(len(V))]for V in (O,R,Q)]
 masks=A,B,C;seq=[];dead=[]
 for h,(w,W)in enumerate(U):
    rows=[];scale=w
    for k,Y in enumerate(W):
        z=(k+1)%3;s=S[z];c0,U0=normalize({pos[k][i//s]*s+pos[z][i%s]:v for i,v in Y if pos[k][i//s]*s+pos[z][i%s]not in masks[k]})
        if not c0:dead.append(h);break
        scale*=c0;rows.append(U0)
    else:seq.append((scale,rows))
 n=len(seq);assert (n<=K['rank'] if K.get('allowed_incidental_deletions')else n==K['rank']),(n,K['rank']);print('count',S,n,len(dead),flush=True)
 if not materialize:return
 stem=f'{a}x{b}x{c}_m{n}_Q_B-E35-C-full-paired-chart-'+Path(target).name.removesuffix('-certificate.json').split('_Q_',1)[-1][-62:]
 fn=stem+'.txt.gz';h=hashlib.sha256()
 with gzip.GzipFile(filename=fn,mode='wb',mtime=0,compresslevel=3)as z:
    class Sink:
        def write(self,q):h.update(q);z.write(q)
    out=Sink();out.write(f'FMMQ1 {a} {b} {c} {n}\n'.encode())
    for w,Y in seq:write(out,w,Y)
 V=json.loads(subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',fn,*[f'{k}:{i}'for k,F0 in enumerate(masks)for i in sorted(F0)]],text=True));assert V['violations']==0
 Path(stem+'.verify.log').write_text(json.dumps(V)+'\n')
 J=dict(K,shape=S,rank=n,source=p.name,source_rank=r,A_holes=sorted(A),B_holes=sorted(B),C_holes=sorted(C),mask_source=Path(target).name,archive=fn,omitted_source_terms=dead,sha256_uncompressed=h.hexdigest(),verification=V)
 for k,(g,o)in enumerate(zip(G,(O,R,Q),strict=True)):
    J[('short_basis_G0','inner_basis_G1','long_basis_G2')[k]]=[[int(row[i])for i in o]for row in g]
 Path(stem+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('A_holes','B_holes','C_holes','omitted_source_terms','short_basis_G0','inner_basis_G1','long_basis_G2')},flush=True)

def dump(src,target,out,base=None):
 p=Path(src);P=mask_doc(target);S,r,U,G=transform_source(src);a,b,c=S
 A,B,C=[frozenset(P.get(k+'_holes',[]))for k in 'ABC'];assert not A and a<=64 and b<=64 and c<=64
 K=json.loads(Path(base).read_text())if base else None
 if K and 'selected_names'in K:
    J=K['selected_names'];E=K['upper_masked_names'];d=a//2
    right=list(J)+[d+j for j in J];O=[i for i in range(a)if i not in right]+right
    left=[0]+[j for j in J if j]+[d+j for j in E];n=len(left);w=len({i%c for i in B})
    if n>w>0:left=left[1:]+left[:1]
    Q=[i for i in range(c)if i not in left]+left
 else:O,Q=list(range(a)),list(range(c))
 def blocks(R,sz):
    J=defaultdict(int)
    for i in R:u,v=divmod(i,sz);J[u]|=1<<v
    return J
 def emit(f,V):f.write(' '.join(map(str,V))+'\n')
 with open(out,'w')as f:
    emit(f,(*S,r));emit(f,O);emit(f,Q)
    for M,rows,cols in ((B,b,c),(C,c,a)):
        A=blocks(M,cols);emit(f,[A[i]for i in range(rows)])
    for w,T in U:
        for W,n in zip(T[1:],(c,a),strict=True):
            J=blocks([i for i,v in W],n);emit(f,[len(J),*(s for k,v in sorted(J.items())for s in (k,v))])
 print(S,r,'dataset',out,flush=True)
if __name__=='__main__':
 if sys.argv[1]=='dump':dump(*sys.argv[2:])
 else:rearrange(*sys.argv[2:])
