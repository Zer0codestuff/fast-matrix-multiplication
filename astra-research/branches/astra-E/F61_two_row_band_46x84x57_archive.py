"""Compile repeated cross-group transfer and two-row masks at the adjacent format 46x84x57."""
from pathlib import Path
import sys,json,time,gzip,hashlib,subprocess,re
p=Path(__file__).parent

def run():
 t0=time.time();s=p/'F49-F46-replay-exact-inputs.txt';L=s.read_text().splitlines();J=json.loads((p/'46x86x57_m97233_Q_F46-tenfold-cross-group-channel-certificate.json').read_text());path=p.parents[2];aa,x,y,c,q,N=map(int,L[0].split());x=20;L[0]=' '.join(map(str,(aa,x,y,c,q,N)));shape=(2*aa,2*(x+y),7*c+5*q);assert shape==(46,84,57);W=[[aa]*2,[y,y,x,x],[c+q]*5+[c]*2];
 q0={2:(643,p/'2x20x23_m643_Q_F56-Orly-public.txt.gz'),12:(3126,p/'12x20x23_m3126_Q_F56-Orly-public.txt.gz'),22:(5253,p/'20x22x23_m5253_Q_E37_A_row_fill-uniform-piA-incoming.txt.gz')};
 for i,h in enumerate(J['groups']):
    l=L[1+2*i].split();old_a,old_b,d,m,k=map(int,l[1:]);assert h['shape']==[old_a,old_b,d];assert k==h['high_rank'];
    if i in (10,15):
       n=20 if i==10 else 10;t=next(p.glob(f'23x22x22_m*_Q_F59-B-mask-rows20-21-width{n}-certificate.json'));k0=json.loads(t.read_text());f=p/k0['name'];audit=json.loads((p/f'F59-B-TWO-ROWS-WIDTH{n}-MASKED-BRENT.log').read_text());assert audit['rank']==k0['rank'] and audit['violations']==0;h.update(source=str(f.relative_to(path)),sha256_leaf=k0['sha256'],short_square_B_mask=n,count=k0['rank'],nominal=k0['rank']);l[0]=str(f);l[-2]=str(k0['rank']);
       Q=list(map(int,L[2+2*i].split()));B0=[Q[8:8+28],Q[8+28+14:8+2*28+14]];top=8+2*(28+14);T0=[Q[top+30*r:top+30*r+20]for r in range(k)]
       for u in (20,21):
          for v in k0['masked_B_cols']:
             assert v>=2*c;B=T0[(v-2*c)%k];assert all(B[a*5+b]==0 for a in range(4) if u<W[1][a]for b in range(5));
    elif old_b==21:
       m,f=q0[d];l[0]=str(f);l[2]=str(x);l[-2]=str(m);sha=hashlib.sha256(gzip.open(f,'rb').read()).hexdigest();h.update(source=str(f.relative_to(path)),sha256_leaf=sha,count=m,nominal=m,shape=[old_a,x,d]);
    L[1+2*i]=' '.join(l)
 nom=sum(h['count']for h in J['groups']);assert nom<=96330,nom
 spool=p/'F61-46x84x57-B-masked-body.tmp.gz';result=subprocess.check_output([p/'F58_fast_compile_sparse_archive.run',spool],input='\n'.join(L)+'\n',text=True);print(result,flush=True);R=json.loads(result.strip().splitlines()[-1]);n=R['all_archive_rows'];assert len(J['groups'])==23 and n<=nom
 for k,l in zip(J['groups'],result.strip().splitlines()[:23],strict=True):
   m=int(l.split()[-1]);assert m<=k['count'];k['count']=m;k['zero_substitutions']=k['nominal']-m
 name=f'46x84x57_m{n}_Q_F61-two-row-band-specialized-cross-group';sha=hashlib.sha256();f=p/(name+'.txt.gz');tmp=p/(name+'.txt.gz.tmp')
 with gzip.GzipFile(filename=tmp,mode='wb',mtime=0,compresslevel=3)as z,gzip.open(spool,'rb')as f0:
    s=f'FMMQ1 46 84 57 {n}\n'.encode();z.write(s);sha.update(s)
    while True:
      u=f0.read(2**20)
      if not u:break
      z.write(u);sha.update(u)
 tmp.rename(f);spool.unlink();J.update(shape=shape,rank=n,artifact=f.name,sha256_uncompressed=sha.hexdigest(),original_unmasked_archive=96467,nominal_with_band=nom,params=[23,20,22,1,10],previous_matched_tabled=None,physical_compiler='independent direct sparse block scatter',compiler_totals=R,seconds=time.time()-t0);(p/(name+'-certificate.json')).write_text(json.dumps(J,indent=2)+'\n');print({k:v for k,v in J.items()if k not in ('groups','changes')},flush=True)
 (p/'F61-46x84x57-replay-exact-inputs.txt').write_text('\n'.join(L)+'\n')
if __name__=='__main__':run()
