"""Compile literal jointly masked E35 E81 pricing witness; exact public leaves."""
from pathlib import Path
from itertools import product,accumulate
from collections import defaultdict
from fractions import Fraction as F
from tempfile import NamedTemporaryFile
from math import gcd,lcm
import gzip,sys,json,time,shutil,hashlib
from F04_materialize_grouped_outer import from_file
from E48_outer_flag_gauges import read as outer_read
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from five_cut_transport import ROOT
from merge_weighted_pairs_exact import write,norm
p=Path(__file__).parent

def run(joint=True):
 J=json.loads((p/'F86-F81-native-pilot-stencil.json').read_text());Q=J['source'];q=tuple(Q['shape']);assert Q['perm']==[0,1,2]
 DB={z['file']:z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 raw=[tuple(C(X.tolist()) for X in V)for V in outer_read(q,DB[Q['file']])];assert check_q(q,raw);D=tuple(J['shape']);assert D==(33,51,55);W=J['widths'];P=[list(accumulate((0,*x)))for x in W];A=[[{(i,j):F(str(S[i,j])) for i,j in product(range(S.nrows()),range(S.ncols())) if S[i,j]}for S in T]for T in raw]
 stock=json.loads((p/'F86-all-stock-leaves-certificate.json').read_text());H={tuple(z['shape']):p/z['artifact']for z in stock};H[(18,18,19)]=p/'18x18x19_m3217_Q_odd_LITA_successive_defect_fill.txt.gz';cache={};out=[];N=0;tm=time.perf_counter();expected=0
 body=p/('F86-mask-'+str(int(joint))+'-body.txt.gz');log=p/('F86-mask-'+str(int(joint))+'-group-certificate.json')
 with gzip.GzipFile(filename=str(body),mode='wb',mtime=0,compresslevel=3)as Z:
   for G in J['groups']:
      a,b=G['group'];K=tuple(G['shape']);maxprice=G['new']if joint else G['old'];f=H[tuple(sorted(K))]
      use_joint=(a,b)==(8,23) and joint
      if use_joint:f=p/'18x18x19_m3172_Q_F86-d9-short-A-long-C.txt.gz'
      elif (a,b) in {(8,23),(11,26)}:
        f=p/'18x18x19_m3193_Q_F86-d9-short-A.txt.gz' if a==11 else p/'18x18x19_m3190_Q_F86-d9-long-C.txt.gz'
      if (f,K) not in cache:cache[f,K]=from_file(f,K)[1]
      V=cache[f,K];assert len(V)==maxprice,(G,len(V),f);expected+=len(V)
      M=[];units=[(t,x)for t,S in zip((a,b),G['units'],strict=True)for x in range(S[2])];assert len(units)==K[2]
      A0=A[a][0];s0=next(iter(A0.values()));A1={k:v/s0 for k,v in A0.items()};k=next(iter(A0));U={a:s0,b:A[b][0][k]};assert A[b][0]=={k:v*U[b]for k,v in A1.items()}
      for j in range(3):
         m=(j+1)%3;L=[]
         for i,l in product(range(K[j]),range(K[m])):
            x,y=i,l;t=a
            if j==2:t,x=units[i]
            if m==2:t,y=units[l]
            B=A1 if j==0 else A[t][j];B0=[((P[j][u]+x)*D[m]+P[m][v]+y,c*(U[t] if j==2 else 1))for (u,v),c in B.items()if x<W[j][u] and y<W[m][v]];L.append(B0)
         assert {i for i,x in enumerate(L)if not x}=={i*K[m]+l for i,l in G['missing'][j]}
         M.append(L)
      dead=[];ini=N
      for k,(w,F0) in enumerate(V):
         P0=[]
         for j,L in enumerate(F0):
            X=defaultdict(F)
            for i,v in L:
               for u,c in M[j][i]:X[u]+=v*c
            X={i:x for i,x in X.items()if x}
            if not X:break
            l=lcm(*(x.denominator for x in X.values()));Y=tuple(sorted((i,int(x*l))for i,x in X.items()));h=gcd(*(x for i,x in Y));h=h if Y[0][1]>0 else -h
            P0.append(tuple((i,x//h)for i,x in Y));w*=F(h,l)
         if len(P0)==3:write(Z,w,P0);N+=1
         else:dead.append(k)
      Y=dict(group=[a,b],active=N-ini,nominal=len(V),dead=dead,inner=K,source=f.name,leaf_sha=hashlib.sha256(gzip.open(f,'rb').read()).hexdigest());out.append(Y);print(Y,time.perf_counter()-tm,flush=True)
 assert expected==(J['new']if joint else J['old']);A0=('FMMQ1 '+' '.join(map(str,(*D,N)))+'\n').encode();h=hashlib.sha256(A0)
 f=p/('x'.join(map(str,D))+f'_m{N}_Q_F86-coupled-mask-outer'+(''if joint else '-prior')+'.txt.gz')
 with open(f,'wb')as g:
    with gzip.GzipFile(fileobj=g,mode='wb',mtime=0,compresslevel=3)as z:z.write(A0)
    with open(body,'rb')as q0:shutil.copyfileobj(q0,g)
 with gzip.open(body,'rb')as z:
    for C0 in iter(lambda:z.read(1<<20),b''):h.update(C0)
 body.unlink();R=dict(shape=D,active=N,nominal=expected,prior_table=J['old'],artifact=f.name,sha=h.hexdigest(),outer_coefficients=q[0]*q[1]*q[1]*q[2]*q[2]*q[0],source=Q,widths=W,groups=out,secs=time.perf_counter()-tm)
 log.write_text(json.dumps(R,indent=2)+'\n');print({k:v for k,v in R.items() if k!='groups'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
