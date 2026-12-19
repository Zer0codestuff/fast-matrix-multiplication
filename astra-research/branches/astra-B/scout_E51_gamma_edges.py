"""The Γ equation of each allowed anchor-free duplicate cohort, with exact coefficient norm."""
from itertools import permutations
from fractions import Fraction as F
from pathlib import Path
import sys,json,time
from compile_E35_odd_steiner import build_map, raw_module, rebase, explicit_completion, drops,trace
from compile_E51_arithmetic import multishear,full_portfolio
from complete_fmm_crop import rows

def run(n,K):
    start=time.monotonic();d=n//2;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));M=raw_module(n,False)
    old=drops(d,(0,),True);_,proj,tagset,bad=multishear(n,K);T,O=build_map(n,0,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=proj)
    tags=[(k,w,h)for f,T0 in trace(M,d)for k,w,h in T0 if (k,w,h) not in old];I={t:i for i,t in enumerate(tags)};R=rows(T);out=[]
    for i,j in permutations((x for x in range(d) if x not in K),2):
        p=('edge',(i,j),4);dup=('edge',(i,j),11)
        if p not in I or dup not in I or p in bad or dup in bad:continue
        piv,extra=full_portfolio(d,K,True,True,(i,j));assert len(piv)==len(set(piv));assert dup in extra
        G=R(O[I[p]]);assert G==R(O[I[dup]]) and G
        out.append(dict(edge=[i,j],raw_coefficients=[[k,str(v)]for k,v in sorted(G.items())],l1=sum(abs(v)for v in G.values()),support=len(G)))
    out.sort(key=lambda t:(t['l1'],t['support'],t['edge']))
    for U in out:U['l1']=str(U['l1'])
    doc=dict(n=n,K=K,shape=[2*d-len(K),n,n],candidates=out,baseline=next(x for x in out if x['edge']==[2,0]),seconds=time.monotonic()-start)
    Path(f'B-E51-GAMMA-EDGE-PORTFOLIO-n{n}-k{len(K)}.json').write_text(json.dumps(doc,indent=2)+'\n');print({k:v if k!='candidates' else v[:12] for k,v in doc.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
