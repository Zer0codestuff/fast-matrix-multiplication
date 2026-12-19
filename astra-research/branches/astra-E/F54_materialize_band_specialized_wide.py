"""Compile an exact cross-group high-channel tensor witness from F40 plus pinned exact leaf tensors."""
from pathlib import Path
from itertools import product,accumulate
from collections import defaultdict,Counter
from fractions import Fraction as F
import json,sys,time,gzip,hashlib,shutil
from math import gcd,lcm
from flint import fmpq_mat
from sympy import Matrix
p=Path(__file__).parent;D=p.parent/'astra-D';sys.path.insert(0,str(D))
from audit_D43_materialize_dyadic_6d_witness import save,orient
from verify_tensor import read as brentread
from audit_D41_public_leaf_export import encode
from F33_p7_pencil_atlas import source,C
from F35_p7_pencil_uneven_ab import native_axes
from F40_cross_group_rank_substitution import cols,rows
ROOT=p.parents[2]
PATHS={
 (2,21,23):p/'2x21x23_m674_Q_F46-Orly-public.txt.gz',
 (2,22,23):p/'2x22x23_m707_Q_F34-Orly-public.txt.gz',
 (12,21,23):p/'12x21x23_m3230_Q_F46-Orly-public.txt.gz',
 (12,22,23):p/'12x22x23_m3414_Q_F46-Orly-public.txt.gz',
 (21,22,23):ROOT/'.local/oddeep/22x21x23_m5325_Q.txt.gz',
 (22,22,23):ROOT/'.local/odd2/22x22x23_m5413_Q.txt.gz',
}


def flat(T,W):
 return [tuple((i,F(str(x))*W)for i,x in enumerate(z.entries())if x)for z in T]
def tracecheck(q,U):
   J=defaultdict(F)
   for T in U:
      for ((i,x),(j,y),(k,z))in product(*T):J[i,j,k]+=x*y*z
   w={ (i*q[1]+j, j*q[2]+k, k*q[0]+i):1 for i,j,k in product(*map(range,q))}
   assert w=={t:x for t,x in J.items()if x};a,b,c=q;return (a*b*c)**2,len(w)

def emit(leaves,mapping):
 den=[lcm(*(F(z).denominator for k in M for i,z in k))for M in mapping]
 Ma=[[[ (j,int(z*d))for j,z in h]for h in M]for M,d in zip(mapping,den)]
 for w,S in leaves:
  V=[]
  for X,M,dx in zip(S,Ma,den,strict=True):
   R=defaultdict(int)
   for i,z in X:
    for j,c in M[i]:R[j]+=z*c
   T=sorted((j,z)for j,z in R.items()if z)
   if not T:break
   d=gcd(*(z for j,z in T));d=d if T[0][1]>0 else -d;V.append(tuple((j,z//d)for j,z in T));w*=F(d,dx)
  if len(V)==3:yield w,tuple(V)

def build(J,z):
 t0=time.time();q,f,N,Q,W,_=source();r=J['axis_cut'];aa,x,y,base,tail=J['params'];Z=[[aa,aa],[y,y,x,x],[base+tail]*r+[base]*(7-r)];shape=tuple(map(sum,Z));assert shape==(46,86,57);assert tuple(map(sum,Z))==shape;O=list(map(lambda x:list(accumulate((0,*x))),Z));
 G=[C(Matrix(g).tolist())for g in (*J['axes'],z['gauge'])];I=[g.inv()for g in G]
 T=[(I[0]*A*G[1],I[1]*B*G[2],I[2]*V*G[0])for A,B,V in N];lowexact=tracecheck(q,[flat(g,1)for g in T]);
 P=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)), map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True))
 axes=native_axes([*J['axes'],z['gauge']],N,Q,Z);L={};recipe=[];high=[]
 for (i,j),(a,b),(B0,C0),d0 in zip(Q,axes,z['factorization'],z['new_ranks'],strict=True):
    F0=C(B0);S0=C(C0)if d0 else fmpq_mat(0,r*2);assert F0.nrows()==4*r and F0.ncols()==d0 and S0.nrows()==d0 and S0.ncols()==2*r
    A0=T[i][0]/W[i];assert T[j][0]/W[j]==A0
    B1=[I[1]*C([[F0[x*r+y,h]for y in range(r)]for x in range(4)])for h in range(d0)]
    C1=[C([[S0[h,2*y+x]for x in range(2)]for y in range(r)])*G[0]for h in range(d0)]
    for X,Y in zip(B1,C1,strict=True):high.append(flat((A0,X,Y),1))
    def emb(j,M,x,y,s=1):
       k=(j+1)%3
       return tuple(sorted((((O[j][a]+x)*shape[k]+O[k][b]+y,F(str(M[a,b]))*s)for a,b in product(range(M.nrows()),range(M.ncols()))if M[a,b] and x<Z[j][a] and y<Z[k][b])))
    H=(a,b,2*base+d0*tail);k=tuple(sorted(H));m=P[k]+(9 if k==(21,22,23)else 0)
    E=[];F1=[]
    for h in (i,j):
       for y in range(base):
          E.append([emb(1,T[h][1],x,y)for x in range(b)]);F1.append([emb(2,T[h][2],y,x,F(str(W[h])))for x in range(a)])
    for s0 in range(base,base+tail):
       for X,Y in zip(B1,C1,strict=True):
          E.append([emb(1,X,x,s0)for x in range(b)]);F1.append([emb(2,Y,s0,x)for x in range(a)])
    V=( [emb(0,A0,x,y)for x,y in product(range(a),range(b))], [E[h][x]for x,h in product(range(b),range(H[2]))], [F1[h][x]for h,x in product(range(H[2]),range(a))] )
    mask={ (11,17):20,(19,45):10 }.get((i,j),0);key=(H,mask)
    if key not in L:
       if mask:
          assert H==(23,22,22);S0=next(p.glob(f'23x22x22_m*_Q_F52-B-mask-row21-width{mask}-certificate.json'));Y0=json.loads(S0.read_text());path=p/Y0['name'];m=Y0['rank'];
          audit=json.loads((p/f'F52-B-WIDTH{mask}-MASKED-BRENT.log').read_text());assert audit['rank']==m and audit['violations']==0
       else:path=PATHS[k]
       d,Y,ring,layout,sha=brentread(path);assert ring=='Q' and layout=='trace'
       h0,X=orient((d,[(w,(X,Y,Z))for w,X,Y,Z in Y]),H);assert h0==H and len(X)==m;L[key]=(X,str(path.relative_to(ROOT)),sha,m)
    else:m=L[key][3]
    recipe.append(((i,j),H,V,m,d0,mask))
 highexact=tracecheck((2,4,r),high);assert len(high)==sum(z['new_ranks']);rr=sum(k[3]for k in recipe);assert rr<=97161,rr;R=[]
 def out():
    for g,H,V,m,d0,mask in recipe:
       A,path,sha,m=L[H,mask];n=0
       for w,X in emit(A,V):yield w,X;n+=1
       D0=dict(group=g,shape=H,count=n,nominal=m,zero_substitutions=m-n,high_rank=d0,short_square_B_mask=mask,source=path,sha256_leaf=sha);R.append(D0);print(D0,time.time()-t0,flush=True)
 q0='x'.join(map(str,shape));spool=p/(q0+'-F54-rows.tmp.gz');a0=0
 with gzip.GzipFile(filename=spool, mode='wb',mtime=0,compresslevel=2)as dest:
    for w,X in out():dest.write(encode(w,X));a0+=1
 assert len(R)==23 and a0==sum(q['count']for q in R)
 name=q0+f'_m{a0}_Q_F54-band-specialized-cross-group';hh=hashlib.sha256();temp=p/(name+'.txt.gz.tmp');
 with gzip.GzipFile(filename=temp, mode='wb',mtime=0,compresslevel=3)as dest,gzip.open(spool,'rb')as F0:
    H=('FMMQ1 '+' '.join(map(str,(*shape,a0)))+'\n').encode();dest.write(H);hh.update(H)
    while True:
       b=F0.read(2**20)
       if not b:break
       dest.write(b);hh.update(b)
 temp.rename(p/(name+'.txt.gz'));spool.unlink();sha=hh.hexdigest()
 cert=dict(shape=shape,rank=a0,nominal_rank=rr,extra_structural_zero_terms=rr-a0,source=f,basis=z['basis'],previous_same_chart_tabled=101839,previous_matched_tabled=99106,price_overlay_of_unmaterialized_leaf=36,params=J['params'],changes=z['changes'],outer_exact=lowexact,high_regauged_exact=highexact,artifact=name+'.txt.gz',sha256_uncompressed=sha,groups=R,seconds=time.time()-t0)
 (p/(name+'-certificate.json')).write_text(json.dumps(cert,indent=2)+'\n');print({k:v for k,v in cert.items()if k not in ('groups','changes')},flush=True)
if __name__=='__main__':
 J=json.loads(Path(sys.argv[1]).read_text());Z=min(J['results'],key=lambda t:t['rank']);assert Z['changes'];J['params']=(23,21,22,1,10);build(J,Z)
