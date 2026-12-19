"""Compile the 7-group exact F102 fixture with its 2 materialized leaves."""
from pathlib import Path
from itertools import product
from collections import defaultdict, Counter
from fractions import Fraction as F
import gzip,hashlib,sys,json,time,subprocess
from flint import fmpq_mat,fmpq
from F98_exceptional_receiver_cancel import sha,zero
from F40_cross_group_rank_substitution import cols,rows,rankfactor,replay
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent

def run(nc=49):
 J=json.loads((p/'F98-PUBLIC-CATALOG-DESIGNATED-RECEIVER-n12.json').read_text())['wins'][nc];q=tuple(J['shape']);assert q==(2,2,7)and J['ordinary_orientation']==0 and J['cut']==[0,1,5];r=3;G=J['group_tags'];M=J['move'];D0=(48,48,37);W0=[[24,24],[24,24],[11,11,1,1,1,11,1]];assert tuple(map(sum,W0))==D0
 T0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==J['source']);T=[tuple(C(V.tolist())for V in U)for U in outer_read(q,T0)];assert check_q(q,T);assert len(T)==25
 V=[];W=[];L=[]
 for U in T:
    h=next(z for z in U[0].entries()if z);V.append(U[0]/h);W.append(h)
 assert all(V[A[0]]==V[j]for A in G for j in A);U=fmpq_mat([[V[A[0]].entries()[j]for A in G]for j in range(4)]);H=[]
 for A in G:
    x=fmpq_mat(6,6)
    for i in A:
        v0=cols(T[i][1],J['cut']).entries();w0=rows(T[i][2],J['cut']).entries();x+=fmpq_mat([[W[i]*u*v for v in w0]for u in v0]);
    H.append(x)
 B=H.copy();P=C(M['raw']);B[M['pivot']]-=P
 for j,c in M['relation']:B[j]+=fmpq(str(c))*P
 replay(U,H,B);assert [x.rank()for x in H]==M['before'] and [x.rank()for x in B]==M['after']
 Leaf={13:p/'13x24x24_m4214_Q_F111-Orly-pinned.txt.gz',24:p/'24x24x24_m6476_Q_even_F07-inner-LITA.txt.gz'};count={13:4214,24:6476};log=[];inp=['1 10 7',' '.join(str(x)for S in W0 for x in S)];exact=[]
 for j,(A,X) in enumerate(zip(G,B,strict=True)):
    L,R=rankfactor(X);h=L.ncols();s=len(A)+10*h;f=Leaf[s];data=[V[A[0]]];S=[]
    for t in A:data.extend([T[t][1],W[t]*T[t][2]])
    for t in range(h):
       v=fmpq_mat(2,7);w=fmpq_mat(7,2)
       for i,b in product(range(2),range(r)):
          c=J['cut'][b];v[i,c]=L[i*r+b,t];w[c,i]=R[t,b*2+i]
       data.extend([v,w]);S.append((sha(v),sha(w)))
    assert all(v.denominator==1 for A0 in data for v in A0.entries());inp.append(f'{f} 24 24 {s} {count[s]} {len(A)} {h}');inp.append(' '.join(str(v)for U0 in data for v in U0.entries()));exact.append(dict(group=j,original_terms=A,old_high=sha(H[j]),new_high=sha(X),factored_pairs=S,leaf_shape=[24,24,s],leaf_nominal=count[s],leaf_name=f.name,leaf_sha=hashlib.sha256(gzip.open(f,'rb').read()).hexdigest()))
 out=p/'F111-48x48x37-inputs.txt';out.write_text('\n'.join(inp)+'\n');spool=p/'F111-grouped-body.tmp.gz';result=subprocess.check_output([p/'F106_fast_compile_2x2x7_cross_group.run',spool],input=out.read_text(),text=True);print(result,flush=True);S0=result.strip().splitlines();stat=json.loads(S0[-1]);rank=stat['all_archive_rows'];assert rank<=38546 and stat['mismatches']==0
 for S,row in zip(exact,S0[:-1],strict=True):S['active']=int(row.split()[-1]);assert S['active']<=S['leaf_nominal']
 name=f'48x48x37_m{rank}_Q_F111-exceptional-group-transfer';f=p/(name+'.txt.gz');b=f'FMMQ1 48 48 37 {rank}\n'.encode();hh=hashlib.sha256(b)
 with gzip.GzipFile(filename=f,mode='wb',mtime=0,compresslevel=2)as z,gzip.open(spool,'rb')as a:
    z.write(b)
    while True:
       b=a.read(1<<20)
       if not b:break
       z.write(b);hh.update(b)
 spool.unlink();O=dict(shape=D0,rank=rank,raw_sha=hh.hexdigest(),artifact=f.name,nominal=38546,prior_same_packing_and_gauge_price=40939,measured_scoped_prior=39107,source=J['source'],fixture_index=nc,profiles=M,outer_Brent=(2*2*7)**2,high_equalities=4*6*6,group_instructions=exact,physical_stats=stat,outer_widths=W0);
 (p/(name+'-certificate.json')).write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k!='group_instructions'},flush=True)
if __name__=='__main__':run()
