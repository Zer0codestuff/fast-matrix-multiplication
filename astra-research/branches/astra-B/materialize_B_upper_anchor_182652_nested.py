"""Exact three public/nested subrecipes for the d21 upper-anchor Strassen witness."""
from pathlib import Path
from itertools import product,accumulate
from fractions import Fraction as F
from collections import defaultdict,Counter
import json,time,hashlib,subprocess
import materialize_B_E35_76_nested_public_leaves as B
import export_B_public_band_leaves as X
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E'
P2='known/section2/2x2x2-r7-perminov_cr15_cn24_ZT_reduced-e498eb7.json'
P63='derived/section7/3x7x4-r63-derived-3ccde91.json'
PIN='5409bc96ac7af970e59cacd66c7bc1a17c6e843f'
def compose(G,W,L,tag,expected):
 S,T=G;checks=B.cert(S,T);D=tuple(map(sum,W));pref=[tuple(accumulate((0,*U)))for U in W];V=[];manifest=[]
 for j,(w,G0)in enumerate(T):
    F0=[tuple((i//S[(k+1)%3],i%S[(k+1)%3],v)for i,v in Z)for k,Z in enumerate(G0)]
    K=tuple(min(max(W[k][a]for a,b,v in F0[k]),max(W[k][b]for a,b,v in F0[(k+2)%3]))for k in range(3));p=L[tuple(sorted(K))];_,A=B.orient(B.raw(p),K);M=[]
    for k in range(3):
        n=(k+1)%3;M.append([tuple(((pref[k][a]+x)*D[n]+pref[n][b]+y,v)for a,b,v in F0[k]if x<W[k][a]and y<W[n][b])for x,y in product(range(K[k]),range(K[n]))])
    for z,Y in A:
        H=[];m=w*z
        for k,Z in enumerate(Y):
            Q=defaultdict(int)
            for i,v in Z:
                for h,u in M[k][i]:Q[h]+=u*v
            g,form=B.normalize(Q)
            if not g:break
            m*=g;H.append(form)
        if len(H)==3:V.append((m,H))
    manifest.append(dict(term=j,source=p,shape=K,count=len(A)))
 assert len(V)==expected==sum(J['count']for J in manifest),(D,len(V),expected,Counter(tuple(J['shape'])for J in manifest))
 R=B.emit(D,V,tag);R.update(outer_exact_entries=checks,partitions=W,outer_shape=S,leaves=manifest);return R

def run():
 t0=time.monotonic();L={};J={}
 H,_=B.Smirnov40();Z=B.emit(*B.orient(H,(3,6,3)),'upper-anchor-primitive40');L[(3,3,6)]=Z['archive'];J[Z['archive']]=Z
 G=B.cat('known/section6/3x4x6-r54-perminov_ZT-7a45d75.json');Z=B.emit(*B.orient(G,(3,6,4)),'upper-anchor-primitive54');L[(3,4,6)]=Z['archive'];J[Z['archive']]=Z;assert Z['rank']==54
 G=B.cat(P63);assert sorted(G[0])==[3,4,7]
 G=B.orient(G,(4,3,7))
 K=compose(G,((3,)*4,(6,)*3,(4,3,3,3,3,3,3)),L,'upper-anchor-E173',2688);L[(12,18,22)]=K['archive'];J[K['archive']]=K
 L[(12,18,21)]='12x18x21_m2520_Q_B-C-lower76-kron40x63.txt.gz'
 G=B.cat(P2)
 S=compose(G,((12,12),(18,18),(21,21)),L,'upper-anchor-Strassen',17640);J[S['archive']]=S
 Q=compose(G,((12,12),(18,18),(22,21)),L,'upper-anchor-Strassen',18312);J[Q['archive']]=Q
 name='4x14x14_r521-Orly-public-source.json';url=f'https://raw.githubusercontent.com/avivorly/matmul-explicit-schemes/{PIN}/r13/4x14x14-r521.json';sha='0adce0e3956ffa54bb5c47b21a3a789892bcd73318ac81b700b983df975c4d77'
 if not (HERE/name).exists():
     data=subprocess.check_output(['curl','-fsSL','--max-time','25',url]);assert hashlib.sha256(data).hexdigest()==sha;(HERE/name).write_bytes(data)
 X.SOURCES[name]=sha,url;C=X.go(name);J[C['archive']]=C
 F=B.orient(B.raw(C['archive']),(14,14,4));Z=B.emit(*B.kron(B.orient(H,(3,3,6)),F),'upper-anchor-kron40x521');assert Z['rank']==20840;J[Z['archive']]=Z
 doc=dict(exact_plans=J,target_archives=[S['archive'],Q['archive'],Z['archive']],all_checked=[],seconds=time.monotonic()-t0)
 p=HERE/'B-E35-UPPER-ANCHOR-182652-NESTED-LEAVES.json';p.write_text(json.dumps(doc,indent=2)+'\n')
 for f in J:
    R=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',f],text=True);Q=json.loads(R);assert Q['violations']==0
    (HERE/(f.removesuffix('.txt.gz')+'.verify.log')).write_text(R);doc['all_checked'].append(dict(archive=f,**Q));p.write_text(json.dumps(doc,indent=2)+'\n');print(f,Q,flush=True)
 doc['seconds']=time.monotonic()-t0;p.write_text(json.dumps(doc,indent=2)+'\n')
if __name__=='__main__':run()
