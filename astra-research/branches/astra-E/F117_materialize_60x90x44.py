"""Compile the 11-group exceptional F113 r27 fixture at 60×90×44."""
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
 J=json.loads((p/'F113-PUBLIC-CUT-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][nc];X=J['source'];Q=tuple(X['shape']);assert Q==(2,3,5)and X['ordinary_orientation']==0 and X['cut']==[0,1,4];r=3;G=X['group_tags'];M=X['move'];D0=(60,90,44);W0=[[30,30],[30,30,30],[14,14,1,1,14]];assert tuple(map(sum,W0))==D0
 T0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==X['source']);T=[tuple(C(V.tolist())for V in U)for U in outer_read(Q,T0)];assert check_q(Q,T);assert len(T)==27
 V=[];W=[]
 for U in T:
    h=next(z for z in U[0].entries()if z);V.append(U[0]/h);W.append(h)
 assert all(V[A[0]]==V[j]for A in G for j in A);U=fmpq_mat([[V[A[0]].entries()[j]for A in G]for j in range(6)]);H=[]
 for A in G:
    x=fmpq_mat(9,6)
    for i in A:
        v0=cols(T[i][1],X['cut']).entries();w0=rows(T[i][2],X['cut']).entries();x+=fmpq_mat([[W[i]*u*v for v in w0]for u in v0]);
    H.append(x)
 B=H.copy();P=C(M['raw']);B[M['pivot']]-=P
 for j,c in M['relation']:B[j]+=fmpq(str(c))*P
 replay(U,H,B);assert [x.rank()for x in H]==M['before'] and [x.rank()for x in B]==M['after']
 Leaf={15:p/'15x30x30_m7120_Q_F117-stock.txt.gz',29:ROOT/'.local/rebuilt/29x30x30_m11769_Q.txt.gz'};count={15:7120,29:11769};inp=['1 13 11',' '.join(' '.join(map(str,(len(g),*g)))for g in W0)];exact=[]
 for j,(A,X0) in enumerate(zip(G,B,strict=True)):
    L,R=rankfactor(X0);h=L.ncols();s=len(A)+13*h;f=Leaf[s];data=[V[A[0]]];S=[]
    for t in A:data.extend([T[t][1],W[t]*T[t][2]])
    for t in range(h):
       v=fmpq_mat(3,5);w=fmpq_mat(5,2)
       for i,b in product(range(3),range(r)):
          c=X['cut'][b];v[i,c]=L[i*r+b,t];
          if i<2:w[c,i]=R[t,b*2+i]
       data.extend([v,w]);S.append((sha(v),sha(w)))
    assert all(v.denominator==1 for A0 in data for v in A0.entries());inp.append(f'{f} 30 30 {s} {count[s]} {len(A)} {h}');inp.append(' '.join(str(v)for U0 in data for v in U0.entries()));exact.append(dict(group=j,original_terms=A,old_high=sha(H[j]),new_high=sha(X0),factored_pairs=S,leaf_shape=[30,30,s],leaf_nominal=count[s],leaf_name=f.name,leaf_sha=hashlib.sha256(gzip.open(f,'rb').read()).hexdigest()))
 out=p/'F117-60x90x44-inputs.txt';out.write_text('\n'.join(inp)+'\n');spool=p/'F117-grouped-body.tmp.gz';result=subprocess.check_output([p/'F117_fast_compile_generic_group_transfer.run',spool],input=out.read_text(),text=True);print(result,flush=True);S0=result.strip().splitlines();stat=json.loads(S0[-1]);rank=stat['all_archive_rows'];assert rank<=101565 and stat['mismatches']==0
 for S,row in zip(exact,S0[:-1],strict=True):S['active']=int(row.split()[-1]);assert S['active']<=S['leaf_nominal']
 name=f'60x90x44_m{rank}_Q_F117-exceptional-group-transfer';f=p/(name+'.txt.gz');b=f'FMMQ1 60 90 44 {rank}\n'.encode();hh=hashlib.sha256(b)
 with gzip.GzipFile(filename=f,mode='wb',mtime=0,compresslevel=2)as z,gzip.open(spool,'rb')as a:
    z.write(b)
    while True:
       b=a.read(1<<20)
       if not b:break
       z.write(b);hh.update(b)
 spool.unlink();O=dict(shape=D0,rank=rank,raw_sha=hh.hexdigest(),artifact=f.name,nominal=101565,matched_literal_prior=101961,source=J['source']['source'],fixture_index=nc,profiles=M,outer_Brent=(2*3*5)**2,high_equalities=6*9*6,group_instructions=exact,physical_stats=stat,outer_widths=W0);
 (p/(name+'-certificate.json')).write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k!='group_instructions'},flush=True)
if __name__=='__main__':run()
