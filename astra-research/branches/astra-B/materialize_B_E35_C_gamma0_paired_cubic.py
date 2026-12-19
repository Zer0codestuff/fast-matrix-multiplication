"""Exact physical C rectangle with selected e_i/l_i and alpha_i/lambda_i flags."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter,defaultdict
from sympy import Matrix
from functools import cache
import gzip,json,hashlib,time,sys,subprocess
from materialize_band_hole_rankone import basis
from scout_band_hole_rankone import Echelon
from install_E51_column_aggregate import normalize,load,read,write
HERE=Path(__file__).resolve().parent

def run(name,J0,E0,paired_B=False,B_width=None):
 t0=time.monotonic();p=Path(name)
 with gzip.open(p,'rt')as f:S,r=load(f);U=tuple(map(read,f));assert len(U)==r
 A=tuple(J0);E=tuple(E0);d=S[0]//2;L=d-1;X=2*d;n=X+1
 assert S[0]==X and S[1]in (X,n)and S[2]==n and list(A)==sorted(set(A))and set(E)<=set(A) and all(0<=j<L for j in A)
 assert not paired_B or S[1]==n
 V=tuple(((j,1),(L,1))for j in A)+tuple(((d+j,1),)for j in A)
 Q=(((X,1),),)+tuple(((d,1),(d+j,-1))for j in A if j)+tuple(((j,1),)for j in E)
 assert len(Q)<=n and len(V)<=X
 G0,H0,b0=basis(X,tuple(range(X-len(V),X)),V)
 if paired_B:
    U0=(((X,1),),)+tuple((((d+j,-1),)if j in E else ((j,1),(L,1),(d+j,-1)))for j in A if j)+tuple(((j,1),(L,1))for j in E)
    assert len(U0)==len(Q)
    def dot(A,B):return sum(dict(A).get(i,0)*v for i,v in B)
    assert all(dot(a,b)==int(i==j)for i,a in enumerate(Q)for j,b in enumerate(U0))
    bw=len(Q)if B_width is None else B_width;assert 1<=bw<=n
    extra=[];V0=[];Er=Echelon()
    for i in range(d):
        a=((i,1),(L,1))if i<L else ((L,1),)
        if i not in E:extra.append(a)
        if i in A:continue
        if i<L:extra.append(a+((d+i,-1),))
        else:extra.append(a+tuple((h,1)for h in range(d,2*d-1))+((2*d-1,-1),))
    extra.append(((2*d-1,1),))
    extra=extra[:max(0,bw-len(Q))]
    for Ve in extra:assert not any(dot(q,Ve)for q in Q)and Er.add(Ve)
    for j in range(n):
        V1={j:1}
        for q,a in zip(Q,U0,strict=True):
            z=dict(q).get(j,0)
            if z:
                for k,v in a:V1[k]=V1.get(k,0)-z*v
        Uv=tuple(sorted((k,v)for k,v in V1.items()if v))
        if Er.add(Uv):V0.append(Uv)
    assert len(V0)+len(extra)+len(U0)==n
    U1=(*U0[1:],U0[0])if bw<len(Q)else U0
    G2=tuple(zip(*[tuple(dict(U).get(i,0)for i in range(n))for U in (*V0,*extra,*U1)]))
    H2=Matrix(G2).inv().tolist()
 else:
    Hp,Gp,b2=basis(n,tuple(range(n-len(Q),n)),Q)
    # The C-left factors are covectors in this physical basis.
    G2,H2=tuple(zip(*Gp)),tuple(zip(*Hp))
 G1=H1=[[int(i==j)for j in range(S[1])]for i in range(S[1])]
 def val(x):
    y=F(x)
    return y.numerator if y.denominator==1 else y
 def sparse(T):return [tuple((i,val(x))for i,x in enumerate(v)if x)for v in T]
 G=list(map(sparse,(G0,G1,G2)));H=list(map(sparse,(tuple(zip(*H0)),tuple(zip(*H1)),tuple(zip(*H2)))))
 CH={(i,j)for i in range(n-len(Q),n)for j in range(X-2*len(A),X)}
 BH={(X,j)for j in range(n-bw,n)}if paired_B else set()
 @cache
 def transform(k,T):
    t=(k+1)%3;Z=defaultdict(int)
    for pos,u in T:
        i,j=divmod(pos,S[t])
        for a,b in G[k][i]:
            for c,e in H[t][j]:
                if (k==2 and (a,c)in CH) or (k==1 and (a,c)in BH):continue
                Z[a*S[t]+c]+=u*b*e
    return normalize(Z)
 rows=[];dead=[];parts=Counter()
 tag=json.loads(p.with_name(p.name.removesuffix('.txt.gz')+'-tags.json').read_text())
 assert len(tag)==r
 for i,(w,W)in enumerate(U):
    Q0=[transform(k,U0)for k,U0 in enumerate(W)]
    if not all(U0[0]for U0 in Q0):
        dead.append(i);a,b,c=tag[i];parts[a,c]+=1
    else:
        f=Q0[0][0]*Q0[1][0]*Q0[2][0];rows.append((w*f,[R[1]for R in Q0]))
 n0=len(rows);stem=f'{X}x{S[1]}x{n}_m{n0}_Q_B-E35-C-gamma0-paired-cubic-s{"_".join(map(str,A))}-e{"_".join(map(str,E))}'
 if paired_B:stem+='-paired-B'+(str(bw)if bw!=len(Q)else '')
 if 'gamma0' not in p.name:stem+='-prior-chart'
 V0=HERE/(stem+'.txt.gz');h=hashlib.sha256()
 with gzip.GzipFile(filename=V0,mode='wb',mtime=0,compresslevel=3)as z:
    class Sink:
        def write(self,q):h.update(q);z.write(q)
    out=Sink();out.write((' '.join(map(str,('FMMQ1',*S,n0)))+'\n').encode())
    for w,RR in rows:write(out,w,RR)
 Q2=dict(shape=S,rank=n0,raw_rank=r,source_rank=r,A_holes=[],short_basis_G0=[[str(v)for v in R]for R in G0],inner_basis_G1=G1,long_basis_G2=[[str(v)for v in R]for R in G2],source=p.name,selected_names=A,upper_masked_names=E,C_holes=sorted(i*X+j for i,j in CH),B_holes=sorted(i*n+j for i,j in BH),archive=V0.name,omitted_source_terms=dead,drop_tags=[(k,v,r1)for (k,v),r1 in sorted(parts.items())],sha256_uncompressed=h.hexdigest(),seconds=time.monotonic()-t0)
 if 'gamma0' in p.name or ({2,3}<=set(A) and 2 in E):
    Sa=set(A);Ea=set(E)
    for j,(k,X0,v)in enumerate(tag):
        if not set(X0)<=Sa:continue
        if k=='cube' and (v==1 or set(X0)<=Ea):assert j in dead,(j,k,X0,v)
        if k=='tri' and (X0[2]in Ea if v==1 else X0[0]in Ea and X0[1]in Ea):assert j in dead,(j,k,X0,v)
 (HERE/(stem+'-certificate.json')).write_text(json.dumps(Q2,indent=2)+'\n');print({k:v for k,v in Q2.items()if k not in ('C_holes','omitted_source_terms','short_basis_G0','inner_basis_G1','long_basis_G2')},flush=True)
if __name__=='__main__':run(sys.argv[1],tuple(map(int,sys.argv[2].split(','))),tuple(map(int,sys.argv[3].split(',')))if sys.argv[3] else (),'--paired-B' in sys.argv[4:],next((int(s.split('=',1)[1])for s in sys.argv[4:]if s.startswith('--B-width=')),None))
