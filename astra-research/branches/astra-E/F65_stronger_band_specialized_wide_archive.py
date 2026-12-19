"""Independent fast native sparse compiler with the two exact physically masked F52 leaves."""
from pathlib import Path
import sys,json,time,gzip,hashlib,subprocess,re
p=Path(__file__).parent

def run():
 t0=time.time();s=p/'F49-F46-replay-exact-inputs.txt';L=s.read_text().splitlines();J=json.loads((p/'46x86x57_m97233_Q_F46-tenfold-cross-group-channel-certificate.json').read_text());path=p.parents[2]
 for i,d in ((10,20),(15,10)):
    h=next(p.glob(f'23x22x22_m*_Q_F52-B-mask-row21-width{d}-certificate.json'));k=json.loads(h.read_text());f=p/k['name'];audit=json.loads((p/f'F52-B-WIDTH{d}-MASKED-BRENT.log').read_text());assert audit['rank']==k['rank'] and audit['violations']==0
    l=L[1+2*i].split();l[0]=str(f);l[-2]=str(k['rank']);L[1+2*i]=' '.join(l);J['groups'][i].update(source=str(f.relative_to(path)),sha256_leaf=k['sha256'],short_square_B_mask=d,count=k['rank'],nominal=k['rank'])
 verified=json.loads((p/'F63-SIDEBOTTOM-PUBLIC-LEAF-PROVENANCE.json').read_text());h0=next(z for z in verified if z['rank']==5316);f=p/h0['artifact']
 for i,h in enumerate(J['groups']):
    if h['nominal']!=5325:continue
    l=L[1+2*i].split();l[0]=str(f);l[-2]='5316';L[1+2*i]=' '.join(l);h.update(source=str(f.relative_to(path)),sha256_leaf=h0['sha256_uncompressed'],count=5316,nominal=5316)
 spool=p/'F65-46x86x57-B-masked-body.tmp.gz';result=subprocess.check_output([p/'F58_fast_compile_sparse_archive.run',spool],input='\n'.join(L)+'\n',text=True);print(result,flush=True);R=json.loads(result.strip().splitlines()[-1]);n=R['all_archive_rows'];assert len(J['groups'])==23 and n<=97125
 for k,l in zip(J['groups'],result.strip().splitlines()[:23],strict=True):
   m=int(l.split()[-1]);assert m<=k['count'];k['count']=m;k['zero_substitutions']=k['nominal']-m
 name=f'46x86x57_m{n}_Q_F65-strong-leaf-band-cross-group';sha=hashlib.sha256();f=p/(name+'.txt.gz');tmp=p/(name+'.txt.gz.tmp')
 with gzip.GzipFile(filename=tmp,mode='wb',mtime=0,compresslevel=3)as z,gzip.open(spool,'rb')as f0:
    s=f'FMMQ1 46 86 57 {n}\n'.encode();z.write(s);sha.update(s)
    while True:
      u=f0.read(2**20)
      if not u:break
      z.write(u);sha.update(u)
 tmp.rename(f);spool.unlink();J.update(rank=n,artifact=f.name,sha256_uncompressed=sha.hexdigest(),original_unmasked_archive=97233,nominal_with_band=97125,physical_compiler='independent direct sparse scatter',compiler_totals=R,seconds=time.time()-t0);(p/(name+'-certificate.json')).write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('groups','changes')},flush=True)
 (p/'F65-46x86x57-replay-exact-inputs.txt').write_text('\n'.join(L)+'\n')
if __name__=='__main__':run()
