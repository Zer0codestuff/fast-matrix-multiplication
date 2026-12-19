"""Physical repeated-transfer archive using the second uniform E35 short-square masked leaf instance."""
from pathlib import Path
import sys,json,time,gzip,hashlib,subprocess,re
p=Path(__file__).parent

def run():
 t0=time.time();s=p/'F49-F46-replay-exact-inputs.txt';L=s.read_text().splitlines();J=json.loads((p/'46x86x57_m97233_Q_F46-tenfold-cross-group-channel-certificate.json').read_text());path=p.parents[2];aa,x,y,c,q,N=25,22,24,1,11,23;L[0]=' '.join(map(str,(aa,x,y,c,q,N)));shape=(2*aa,2*(x+y),7*c+5*q);assert shape==(50,92,62);W=[[aa]*2,[y,y,x,x],[c+q]*5+[c]*2];
 q0={}
 for b,v,y0 in ((22,2,772),(22,13,4140),(24,2,844),(24,13,4406)):
    q0[b,v]=(y0,p/f'{v}x{b}x25_m{y0}_Q_F70-Orly-public.txt.gz')
 q0[22,24]=(6615,p.parent/'astra-D/D41-pinned-public-leaves/22x24x25_m6615_Q_D41-pinned-leaf.txt.gz');q0[24,24]=(6809,p/'24x24x25_m6809_Q_odd_LITA_successive_defect_fill.txt.gz')
 for i,h in enumerate(J['groups']):
    l=L[1+2*i].split();old_a,old_b,d,m,k=map(int,l[1:]);assert h['shape']==[old_a,old_b,d];assert k==h['high_rank'];b=22 if old_b==21 else 24;d=2+q*k;m,f=q0[b,d];
    if i in (10,15):
       n=22 if i==10 else 11;t=next(p.glob(f'25x24x24_m*_Q_F70-B-mask-rows22-23-width{n}-certificate.json'));k0=json.loads(t.read_text());f=p/k0['name'];audit=json.loads((p/f'F70-B-TWO-ROWS-WIDTH{n}-MASKED-BRENT.log').read_text());assert audit['rank']==k0['rank'] and audit['violations']==0;m=k0['rank'];h['short_square_B_mask']=n
       Q=list(map(int,L[2+2*i].split()));top=8+2*(28+14);T0=[Q[top+30*r:top+30*r+20]for r in range(k)]
       for u in (22,23):
          for v in k0['masked_B_cols']:
             assert v>=2*c;B=T0[(v-2*c)%k];assert all(B[a*5+b]==0 for a in range(4) if u<W[1][a]for b in range(5));
    sha=hashlib.sha256(gzip.open(f,'rb').read()).hexdigest();h.update(source=str(f.relative_to(path)),sha256_leaf=sha,count=m,nominal=m,shape=[aa,b,d]);
    L[1+2*i]=' '.join(map(str,(str(f),aa,b,d,m,k)))
 nom=sum(h['count']for h in J['groups']);assert nom<=122171,nom
 spool=p/'F71-50x92x62-B-masked-body.tmp.gz';result=subprocess.check_output([p/'F58_fast_compile_sparse_archive.run',spool],input='\n'.join(L)+'\n',text=True);print(result,flush=True);R=json.loads(result.strip().splitlines()[-1]);n=R['all_archive_rows'];assert len(J['groups'])==23 and n<=nom
 for k,l in zip(J['groups'],result.strip().splitlines()[:23],strict=True):
   m=int(l.split()[-1]);assert m<=k['count'];k['count']=m;k['zero_substitutions']=k['nominal']-m
 name=f'50x92x62_m{n}_Q_F71-uniform-two-row-band-cross-group';sha=hashlib.sha256();f=p/(name+'.txt.gz');tmp=p/(name+'.txt.gz.tmp')
 with gzip.GzipFile(filename=tmp,mode='wb',mtime=0,compresslevel=3)as z,gzip.open(spool,'rb')as f0:
    s=f'FMMQ1 50 92 62 {n}\n'.encode();z.write(s);sha.update(s)
    while True:
      u=f0.read(2**20)
      if not u:break
      z.write(u);sha.update(u)
 tmp.rename(f);spool.unlink();J.update(shape=shape,rank=n,artifact=f.name,sha256_uncompressed=sha.hexdigest(),original_unmasked_archive=122310,nominal_with_band=nom,params=[aa,x,y,c,q],previous_matched_tabled=None,physical_compiler='independent direct sparse block scatter',compiler_totals=R,seconds=time.time()-t0);(p/(name+'-certificate.json')).write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('groups','changes')},flush=True)
 (p/'F71-50x92x62-replay-exact-inputs.txt').write_text('\n'.join(L)+'\n')
if __name__=='__main__':
   ctrl=p/'F71-PUBLIC-P5-CONTROL-50x92x62.json'
   if ctrl.exists() and json.loads(ctrl.read_text())['best']['rank']<=122171:print('Not materialized: the exact public control already dominates this planned recipe.',flush=True)
   else:run()
