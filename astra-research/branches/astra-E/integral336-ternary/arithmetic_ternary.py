#!/usr/bin/env python3
"""Actual addition-only schedules for the ternary witness; exact term and gate replay."""
from pathlib import Path
import gzip,json,hashlib,sys,importlib.util
H=Path(__file__).resolve().parent
E=H.parent
sys.path.insert(0,str(E/'integral720-schedule'))
from linear import cse,reverse,validate,transpose_rows
from freeze import orientation,executable,actual_output

def prior_replay():
    path=E/'integral720-schedule'/'replay.py'
    s=importlib.util.spec_from_file_location('mm8_check_replay',path)
    f=importlib.util.module_from_spec(s);s.loader.exec_module(f)
    return f
def main():
    p=len(sys.argv)>1 and sys.argv[1]=='--polish'
    source=H/('8x8x8-r336-ZT-local-polish.json.gz'if p else '8x8x8-r336-ZT-rebased.json.gz')
    obj=json.loads(gzip.decompress(source.read_bytes()))
    F=obj['term_factors'];r=len(F);n=64
    W=[[{i:c for i,c in enumerate(t[a])if c}for t in F]for a in range(3)]
    run=prior_replay(); T=[];info=[]
    for a,M in enumerate(W):
        C=[]
        for mode,normal in [(1,1),(2,2)]:
            v=cse(M,n,mode,2,normalize=normal)
            if a==2:v=reverse(v)
            C.append((len(v['gates']),mode,normal,v))
        k,mode,normal,P=min(C,key=lambda z:z[:3]);validate(P,M if a<2 else transpose_rows(M,n))
        T.append(P);info.append([mode,normal])
    P=actual_output(T[2],[1 if a*b>0 else -1 for a,b in zip(T[0]['outputs'],T[1]['outputs'],strict=True)])
    g,e=orientation(P,tries=18)
    U=[executable(dict(t,outputs=list(map(abs,t['outputs']))))for t in T[:2]]+[executable(P,g)]
    G=[run.symbolic(t)for t in U];G[2]=transpose_rows(G[2],r)
    for (a,b,c),(v,w,x)in zip(zip(*G,strict=True),zip(*W,strict=True),strict=True):
        assert run.match(a,v)*run.match(b,w)*run.match(c,x)==1
    counts=[len(u['gates'])for u in U]
    D=dict(kind='integer ternary MM8',products=r,add_sub_by_stage=counts,add_sub_total=sum(counts),
      exact_products_matched_up_to_redistribution=r,physical_sign_gates_included=e,cse_kernel_recipe=info,
      source=source.name,source_sha=hashlib.sha256(source.read_bytes()).hexdigest(),
      stages=dict(A=U[0],B=U[1],out=U[2]))
    fp=H/('executable-336-ZT-polish.json.gz'if p else 'executable-336-ZT.json.gz');fp.write_bytes(gzip.compress((json.dumps(D,separators=(',',':'))+'\n').encode(),mtime=0))
    print({k:v for k,v in D.items()if k!='stages'},hashlib.sha256(fp.read_bytes()).hexdigest(),flush=True)
if __name__=='__main__':main()
