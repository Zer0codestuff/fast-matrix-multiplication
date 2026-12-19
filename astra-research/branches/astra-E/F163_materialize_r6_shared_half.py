"""Compile the No-transfer exact benchmark for the 33-group F119 r45 fixture at 12×96×82."""
from pathlib import Path
from itertools import product
import gzip,hashlib,sys,json,time,subprocess
from flint import fmpq_mat,fmpq
from F98_exceptional_receiver_cancel import sha
from F40_cross_group_rank_substitution import cols,rows,rankfactor,replay
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent

def run(nc=0):
 J=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][nc];X=J['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0 and X['cut']==[1,2,4,5,6];r=len(X['cut']);G=X['group_tags'];D0=(12,96,82)
 W0R=json.loads((p/'F155-R45-R6-SHARED-MISSING-RAY-CERTIFICATE.json').read_text())['best'];X=dict(X,cut=W0R['cut']);r=len(X['cut']);Gauge=C(W0R['G']);assert Gauge.det()
 M=W0R['hist'];W0=[[6]*2,[24]*4,[10+2*int(j in X['cut'])for j in range(Q[2])]];assert tuple(map(sum,W0))==D0
 T0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==X['source']);T=[tuple(C(V.tolist())for V in U)for U in outer_read(Q,T0)];assert check_q(Q,T);assert len(T)==45
 Gi=Gauge.inv();T=[(A,B*Gauge,Gi*C0) for A,B,C0 in T];assert check_q(Q,T)
 V=[];W=[]
 for U in T:
    h=next(z for z in U[0].entries()if z);V.append(U[0]/h);W.append(h)
 assert all(V[A[0]]==V[j]for A in G for j in A);U=fmpq_mat([[V[A[0]].entries()[j]for A in G]for j in range(8)]);H=[]
 for A in G:
    x=fmpq_mat(4*r,2*r)
    for i in A:
        v0=cols(T[i][1],X['cut']).entries();w0=rows(T[i][2],X['cut']).entries();x+=fmpq_mat([[W[i]*u*v for v in w0]for u in v0]);
    H.append(x)
 More=json.loads((p/'F161-R6-OPTIMUM-POST-TRANSFER-SEARCH-k4.json').read_text())['result'];assert [x.rank()for x in H]==M and len(G)==33 and all(x==C(v)for x,v in zip(H,More['old_matrices'],strict=True));B=[C(t)for t in More['new_matrices']];replay(U,H,B);assert [x.rank()for x in B]==More['ranks']
 from F135_materialize_r45_fixture_leaves import fname,stockflat
 from F04_materialize_grouped_outer import from_file,put
 from compose_E20_exact_rectangular import kron
 leaf=stockflat('known/section8/2x5x8-r63-perminov_ZT-5d256ee.json','KauersWood63',(2,8,5))
 x=from_file(p/'3x3x6_m40_Q_F135-Smirnov40.txt.gz',(3,3,6));y=from_file(p/leaf['leaf'],(2,8,5));u,RR=kron(x,y);assert u==(6,24,30)and len(RR)==2520;q0=fname(u,2520,'r40x63');w0=put(q0,u,2520,iter(RR))
 S0=json.loads((p/'F135-R45-ALL-FIXTURE-LEAF-ARCHIVES.json').read_text())['leaves']+[dict(shape=u,rank=2520,leaf=q0.name,artifact_sha_uncompressed=w0)]
 Leaf={};count={}
 for z in S0:
    if sorted(z['shape'])[:2]==[6,12] or list(z['shape'][:2])==[6,24]:
       if 24 not in z['shape']:continue
       k0=[w for w in z['shape']];k0.remove(6);k0.remove(24);k0=k0[0];Leaf[k0]=p/z['leaf'];count[k0]=z['rank']
 assert sorted(Leaf)==[12,30,34,35,36]
 inp=['10 2 33',' '.join(' '.join(map(str,(len(g),*g)))for g in W0)];exact=[]
 for j,(A,X0) in enumerate(zip(G,B,strict=True)):
    L,R=rankfactor(X0);h=L.ncols();s=10*len(A)+2*h;f=Leaf[s];data=[V[A[0]]];S=[]
    for t in A:data.extend([T[t][1],W[t]*T[t][2]])
    for t in range(h):
       v=fmpq_mat(4,7);w=fmpq_mat(7,2)
       for i,b in product(range(4),range(r)):
          c=X['cut'][b];v[i,c]=L[i*r+b,t];
          if i<2:w[c,i]=R[t,b*2+i]
       data.extend([v,w]);S.append((sha(v),sha(w)))
    assert all(v.denominator==1 for A0 in data for v in A0.entries());inp.append(f'{f} 6 24 {s} {count[s]} {len(A)} {h}');inp.append(' '.join(str(v)for U0 in data for v in U0.entries()));exact.append(dict(group=j,original_terms=A,old_high=sha(H[j]),new_high=sha(X0),factored_pairs=S,leaf_shape=[6,24,s],leaf_nominal=count[s],leaf_name=f.name,leaf_sha=hashlib.sha256(gzip.open(f,'rb').read()).hexdigest()))
 out=p/'F163-12x96x82-shared-half-inputs.txt';out.write_text('\n'.join(inp)+'\n');spool=p/'F163-grouped-body.tmp.gz';result=subprocess.check_output([p/'F117_fast_compile_generic_group_transfer.run',spool],input=out.read_text(),text=True);print(result,flush=True);S0=result.strip().splitlines();stat=json.loads(S0[-1]);rank=stat['all_archive_rows'];assert rank<=44890 and stat['mismatches']==0
 for S,row in zip(exact,S0[:-1],strict=True):S['active']=int(row.split()[-1]);assert S['active']<=S['leaf_nominal']
 name=f'12x96x82_m{rank}_Q_F163-r6-shared-half-transfer';f=p/(name+'.txt.gz');b=f'FMMQ1 12 96 82 {rank}\n'.encode();hh=hashlib.sha256(b)
 with gzip.GzipFile(filename=f,mode='wb',mtime=0,compresslevel=2)as z,gzip.open(spool,'rb')as a:
    z.write(b)
    while True:
       b=a.read(1<<20)
       if not b:break
       z.write(b);hh.update(b)
 spool.unlink();O=dict(shape=D0,rank=rank,raw_sha=hh.hexdigest(),artifact=f.name,nominal=44890,shared_half_transfer=True,any_rational_C_gauge_any_two_width_catalogue_optimum=44981,source=J['source']['source'],fixture_index=nc,before_profile=M,after_profile=More["ranks"],transfers=More["moves"],outer_gauge=sha(Gauge),outer_Brent=(2*4*7)**2,high_equalities=8*24*12,group_instructions=exact,physical_stats=stat,outer_widths=W0);
 (p/(name+'-certificate.json')).write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k!='group_instructions'},flush=True)
if __name__=='__main__':run()
