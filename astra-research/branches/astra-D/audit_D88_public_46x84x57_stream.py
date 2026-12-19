"""Flat exact 46×84×57 budget control using fully traced p5 leaves."""
import gzip,hashlib,time,json,sys
from itertools import product
from pathlib import Path
from audit_D88_public_baseline_materialize import D,E,export,filepin,leaf
from audit_D88_grouped_leaf_provenance import groups,mapped,exact_emit,outer_mats,shape
from audit_D41_public_leaf_export import encode

if __name__=='__main__':
    W=D/'20x23x23_m5495_Q_D88-He-public.txt.gz'
    Q0=D.parents[2]/'.local/rebuilt/21x23x23_m5599_Q.txt.gz'
    if 'export' in sys.argv:
        export(D/'D88-He-21x23x23_m5608_Q.json.gz','He','9630084096087dfa6c85bdb4dd93ff348fc65476b0900afd34d93599d8f9d7f1')
        raise SystemExit
    lib={
       (21,22,23):E/'21x22x23_m5316_Q_F63-Sidebottom-public.txt.gz',
       (21,23,23):Q0,
       (12,23,42):D/'12x23x42_m6300_Q_D88-Strassen-budget-replay.txt.gz',
       (12,21,23):E/'12x21x23_m3230_Q_F46-Orly-public.txt.gz'}
    J=json.loads((D/'audit_D88_F50_gauged_balanced_control_result.json').read_text());q=(46,84,57);C=next(q0['best']for q0 in J['branches']if q0['shape']==list(q))
    S,U=outer_mats(J['source'],tuple(C['outer_permutation']),C['gauges']);W=C['partitions'];K,P=groups(S,U,W,C['grouped']);t0=time.time();ledger=[];N=nominal=0;zipped=D/'D88-46x84x57-body-spool.gz'
    for k,p in lib.items():filepin(k,p)
    with gzip.GzipFile(filename=zipped,mode='wb',mtime=0,compresslevel=2)as dest:
      for d,G,H in K:
        Y,pr=leaf(H);Z=mapped(S,U,q,W,G,d,H,P);n=0
        for w,X in exact_emit(Y,Z):dest.write(encode(w,X));n+=1
        N+=n;nominal+=len(Y);ledger.append(dict(missing_axis=d,group=G,shape=H,nominal=len(Y),active=n,source=pr));print(G,H,n,N,time.time()-t0,flush=True)
    assert nominal==96031
    name='46x84x57_m'+str(N)+'_Q_D88-public-r34-gauged-control';final=D/(name+'.txt.gz');tmp=D/(name+'.txt.gz.tmp');h=hashlib.sha256()
    with gzip.open(zipped,'rb')as f,gzip.GzipFile(filename=tmp,mode='wb',mtime=0,compresslevel=3)as g:
        z=('FMMQ1 '+' '.join(map(str,(*q,N)))+'\n').encode();h.update(z);g.write(z)
        while z:=f.read(1<<20):h.update(z);g.write(z)
    tmp.replace(final);zipped.unlink()
    R=dict(shape=q,rank=N,nominal=nominal,physical_zeros=nominal-N,artifact=final.name,source=J['source'],table_rank=C['rank'],gauges=C['gauges'],partitions=W,grouped=C['grouped'],composed_exact_outer_coefficients=1600,leaf_count=ledger,sha256_uncompressed=h.hexdigest(),seconds=time.time()-t0)
    (D/(name+'-certificate.json')).write_text(json.dumps(R,indent=2)+'\n');print({k:v for k,v in R.items()if k not in ('leaf_count','grouped')},flush=True)
