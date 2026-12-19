"""Insert the two exact local shared-factor compressions into each F65 physical chart."""
from pathlib import Path
import sys,json,time,gzip,hashlib,subprocess,re
p=Path(__file__).parent

def run(nc):
 t0=time.time();K='46x86x57'if nc==1 else'46x84x57';stem='strong-leaf-band-cross-group'if nc==1 else 'two-row-band-strong-leaf-cross-group';prior=97125 if nc==1 else 96258;prefix='ONE-ROW'if nc==1 else 'TWO-ROWS';R0=(5360,5383)if nc==1 else(5325,5353)
 J=json.loads((p/f'{K}_m{prior}_Q_F65-{stem}-certificate.json').read_text());L=(p/f'F65-{K}-replay-exact-inputs.txt').read_text().splitlines();W=p.parents[2]
 for i,d,v in ((10,20,R0[0]),(15,10,R0[1])):
    f=p/f'23x22x22_m{v}_Q_F72-local-shared-rank-{d}.txt.gz';audit=json.loads((p/f'F72-MASKED-{prefix}-WIDTH{d}-EXACT.log').read_text());assert audit['rank']==v and audit['violations']==0
    l=L[1+2*i].split();l[0]=str(f);l[-2]=str(v);L[1+2*i]=' '.join(l);J['groups'][i].update(source=str(f.relative_to(W)),sha256_leaf=hashlib.sha256(gzip.open(f,'rb').read()).hexdigest(),local_exact_rank_compressed=True,count=v,nominal=v)
 nom=sum(h['count']for h in J['groups']);assert nom==prior-11
 spool=p/f'F74-{K}-body.tmp.gz';result=subprocess.check_output([p/'F58_fast_compile_sparse_archive.run',spool],input='\n'.join(L)+'\n',text=True);print(result,flush=True);R=json.loads(result.strip().splitlines()[-1]);n=R['all_archive_rows'];assert len(J['groups'])==23 and n<=nom
 for k,l in zip(J['groups'],result.strip().splitlines()[:23],strict=True):
   m=int(l.split()[-1]);assert m<=k['count'];k['count']=m;k['zero_substitutions']=k['nominal']-m
 name=f'{K}_m{n}_Q_F74-local-masked-and-cross-group';sha=hashlib.sha256();f=p/(name+'.txt.gz');tmp=p/(name+'.txt.gz.tmp')
 with gzip.GzipFile(filename=tmp,mode='wb',mtime=0,compresslevel=3)as z,gzip.open(spool,'rb')as f0:
    s=f'FMMQ1 {K.replace("x"," ")} {n}\n'.encode();z.write(s);sha.update(s)
    while True:
      u=f0.read(2**20)
      if not u:break
      z.write(u);sha.update(u)
 tmp.rename(f);spool.unlink();J.update(rank=n,nominal_rank=nom,artifact=f.name,sha256_uncompressed=sha.hexdigest(),original_masked_archive=prior,physical_compiler='independent direct sparse block scatter',compiler_totals=R,seconds=time.time()-t0);(p/(name+'-certificate.json')).write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('groups','changes')},flush=True)
 (p/f'F74-{K}-replay-exact-inputs.txt').write_text('\n'.join(L)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
