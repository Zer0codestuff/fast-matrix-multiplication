"""Reproduce the exact ordinary split in the upper-anchor Strassen witness."""
from pathlib import Path
import hashlib,json,time,subprocess
import materialize_B_E35_76_nested_public_leaves as B
from materialize_B_upper_anchor_182652_nested import compose,PIN
import export_B_public_band_leaves as X
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';ROOT=HERE.parents[2]
F0={(2,6,12):111,(2,7,12):128,(2,8,12):144}
def run():
 t0=time.monotonic();L={};J={}
 R=json.loads((ROOT/'.local/ref/renew/avivorly_matmulcatalog-index.json').read_text())['schemes']
 for p in R:
    a=tuple(p['format'])
    if a not in F0 or p['rank']!=F0[a]:continue
    url=f'https://raw.githubusercontent.com/avivorly/matmul-explicit-schemes/{PIN}/'+p['path']
    n=f'{"x".join(map(str,a))}_r{p["rank"]}-Orly-public-source.json';dst=HERE/n
    if not dst.exists():
        data=subprocess.check_output(['curl','-fsSL','--max-time','25',url]);assert hashlib.sha256(data).hexdigest()==p['sha256'];dst.write_bytes(data)
    X.SOURCES[n]=p['sha256'],url;M=X.go(n);f=M['archive'];L[a]=f;J[f]=M
 from sympy import Matrix
 F=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())[14]
 source=F['source']['file'];assert source=='derived/section6/3x3x6-r40-derived-d246191.json'
 U,T0=B.cat(source,True);assert U==(3,3,6)
 M=[Matrix(F['flags'][j][1][0][1])for j in range(3)];N=[U0.inv()for U0 in M]
 H=B.from_matrices(U,[tuple(N[j]*T[j]*M[(j+1)%3]for j in range(3))for T in T0]);Z=[]
 for c,r in [(6,4593),(7,5264)]:
    G=compose(H,((2,2,2),(12,12,12),(c+1,c,c,c,c,c)),L,'upper-anchor-strip',r);J[G['archive']]=G;Z.append(G['archive'])
 T=[];S=(36,43,43);archive='36x37x37_m21086_Q_odd_LITA_successive_defect_fill.txt.gz';sources=[]
 for f,K,s in [(archive,(36,37,37),(0,0,0)),(Z[0],(36,37,6),(0,0,37)),(Z[1],(36,6,43),(0,37,0))]:
    h,V=B.orient(B.raw(f),K);assert h==K;sources.append(dict(source=f,physical_leaf=K,offset=s,rank=len(V)))
    for w,G in V:
        K0=[]
        for k,U in enumerate(G):
            i=(k+1)%3;K0.append(tuple(((b//K[i]+s[k])*S[i]+b%K[i]+s[i],v)for b,v in U))
        T.append((w,tuple(K0)))
 assert len(T)==30943
 G=B.emit(S,T,'upper-anchor-three-block-split');G.update(sources=sources);J[G['archive']]=G
 doc=dict(exact_plans=J,target_archives=[G['archive']],all_checked=[],seconds=time.monotonic()-t0)
 p=HERE/'B-E35-UPPER-ANCHOR-30943-SPLIT.json';p.write_text(json.dumps(doc,indent=2)+'\n')
 for f in [*J,archive]:
    R=subprocess.check_output(['./verify_full_or_staircase_FMMQ.run',f],text=True);Q=json.loads(R);assert Q['violations']==0
    (HERE/(f.removesuffix('.txt.gz')+'.verify.log')).write_text(R);doc['all_checked'].append(dict(archive=f,**Q));p.write_text(json.dumps(doc,indent=2)+'\n');print(f,Q,flush=True)
 doc['seconds']=time.monotonic()-t0;p.write_text(json.dumps(doc,indent=2)+'\n')
if __name__=='__main__':run()
