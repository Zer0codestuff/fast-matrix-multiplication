"""Exact terminal recipes for the 66×73×55 wide-paired Strassen hierarchy."""
from pathlib import Path
from itertools import product
import hashlib,json,subprocess,sys
import materialize_B_E35_76_nested_public_leaves as B
import export_B_public_band_leaves as X
from materialize_E35_one_defect_double_cohort import run as strong
from replay_E51_coupled_51x62x62 import RULES,winograd_certificate
HERE=Path(__file__).resolve().parent;E=HERE.parent/'astra-E';ROOT=HERE.parents[2]
PIN='5409bc96ac7af970e59cacd66c7bc1a17c6e843f';C='known/section2/2x2x2-r7-perminov_cr15_cn24_ZT_reduced-e498eb7.json'
def verify(p):
 p=Path(p);q=HERE/(p.name.removesuffix('.txt.gz')+'.verify.log')
 if not q.exists() or not q.stat().st_size:q.write_text(subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',str(p)],text=True))
 V=json.loads(q.read_text());assert V['violations']==0;return dict(archive=str(p),**V)
def pinned(shape,rank):
 A=json.loads((ROOT/'.local/ref/renew/avivorly_matmulcatalog-index.json').read_text())['schemes'];m=next(x for x in A if tuple(x['format'])==shape and x['rank']==rank)
 basename='x'.join(map(str,shape))+f'_r{rank}-Orly-public-source.json';p=HERE/basename;url=f'https://raw.githubusercontent.com/avivorly/matmul-explicit-schemes/{PIN}/'+m['path']
 if not p.exists():b=subprocess.check_output(['curl','-fsSL','--max-time','35',url]);assert hashlib.sha256(b).hexdigest()==m['sha256'];p.write_bytes(b)
 X.SOURCES[basename]=m['sha256'],url;return X.go(basename)
def adaptive(S,T,W,L,tag,price):
 return B.compose(S,T,W,L,tag,price)
def native_stencil(mode):
 T=RULES if mode=='Strassen'else winograd_certificate()['outer_signs'];S=(2,2,2)
 return S,[(B.F(1),[[ (i,v)for i,v in enumerate(R)if v]for R in (a,b,(c[0],c[2],c[1],c[3]))])for a,b,c in T]
def run():
 L=[];checks=[];N={};P=Path('18x19x19_m3416_Q_odd_LITA_successive_defect_fill.txt.gz');assert P.exists()
 J=pinned((12,18,19),2322);pn=J['archive'];L.append(J)
 H,_=B.Smirnov40();Z=B.cat('known/section4/3x3x4-r29-perminov_cr92_cn134_ZT_reduced-199f3fe.json')
 a=B.emit(*B.orient(H,(3,6,3)),'wide113325-r40');b=B.emit(*B.orient(Z,(3,4,3)),'wide113325-r29');L.extend((a,b));S,T=native_stencil('Strassen')
 R=adaptive(S,T,((3,3),(6,4),(3,3)),{(3,3,6):a['archive'],(3,3,4):b['archive']},'wide113325-unequal247',247);assert R['rank']==247;L.append(R)
 Q=B.emit(*B.kron(B.orient(H,(3,3,6)),B.orient(B.raw(R['archive']),(6,10,6))),'wide113325-kron40x247');assert Q['rank']==9880;L.append(Q)
 Q=adaptive(S,T,((9,9),(18,18),(18,18)),{(9,18,18):'9x18x18_m1600_Q_B-C-lower76-anchor-E49-9x18x18.txt.gz'},'wide113325-strassen11200',11200);assert Q['rank']==11200;L.append(Q)
 S,T=native_stencil('Winograd');W=((18,12),(18,19),(18,19));R=[]
 p1=Path('18x19x19_m3362_Q_B-E35-one-defect-dual-cohort-B0-C6-tail.txt.gz')
 if not p1.exists():strong(str(P),0,6,True)
 C0=json.loads(p1.with_name(p1.name.removesuffix('.txt.gz')+'-certificate.json').read_text());q=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',p1,*[f'2:{i}'for i in C0['C_holes']]],text=True);json.loads(q)['violations']==0 or (_ for _ in ()).throw(AssertionError(q));(HERE/(p1.name.removesuffix('.txt.gz')+'.verify.log')).write_text(q)
 H0=B.raw(p1);normal=['../astra-E/18x18x18_m3022_Q_F86-stock.txt.gz','../astra-E/18x18x19_m3217_Q_odd_LITA_successive_defect_fill.txt.gz',str(P),pn,pn,str(p1),pn]
 # Compose the single masked leaf after native axes (0,2,1), and
 # assert each of its physical holes lies outside the outer routing.
 for j,(w,V)in enumerate(T):
    F0=[tuple((i//2,i%2,v)for i,v in H)for H in V];A=tuple(min(max(W[k][a]for a,b,v in F0[k]),max(W[k][b]for a,b,v in F0[(k+2)%3]))for k in range(3));H,XX=B.orient(B.raw(normal[j]),A)
    if j==5:
      H,XX=B.permute(H0,(0,2,1));assert H==A
      masks={(idx%18)*19+idx//18 for idx in C0['C_holes']};assert all(not any(x<W[0][a]and y<W[1][b]for a,b,v in F0[0])for x,y in map(lambda h:divmod(h,19),masks))
    R.append((A,normal[j],XX,w,F0))
 D=tuple(map(sum,W));from itertools import accumulate
 from collections import defaultdict
 pref=[tuple(accumulate((0,*U)))for U in W];V=[];manifest=[]
 for A,p,XX,w,F0 in R:
    M=[];base=len(V)
    for k in range(3):
      z=(k+1)%3;M.append([tuple(((pref[k][a]+x)*D[z]+pref[z][b]+y,v)for a,b,v in F0[k]if x<W[k][a] and y<W[z][b])for x,y in product(range(A[k]),range(A[z]))])
    for z,Y in XX:
      a0=w*z;Q=[]
      for k,G in enumerate(Y):
        H=defaultdict(int)
        for i,v in G:
          for j,s in M[k][i]:H[j]+=v*s
        b0,form=B.normalize(H)
        if not b0:break
        a0*=b0;Q.append(form)
      if len(Q)==3:V.append((a0,Q))
    assert len(V)-base<=len(XX);manifest.append(dict(shape=A,count=len(XX),active=len(V)-base,source=p))
 Q=B.emit(D,V,'wide113325-masked-Winograd19983');assert Q['rank']<=19983;Q.update(leaves=manifest,outer_exact_entries=B.cert(S,T));L.append(Q)
 for e in L:checks.append(verify(e['archive']))
 for p in normal:
    if p!=str(p1):checks.append(verify(p))
 print('complete exact nested',Q['rank'],'and ordinary 9880/11200',manifest,flush=True)
 (HERE/'B-E35-66x73x55-exact-ordinary.json').write_text(json.dumps(dict(recipes=L,exact=checks,masked_nested= C0),indent=2,default=str)+'\n')
if __name__=='__main__':run()
