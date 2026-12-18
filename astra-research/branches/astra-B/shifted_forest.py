"""Compile an exact target forest with a shared signed basis-lifting prepass."""
from pathlib import Path
import sys,json,subprocess
from rectangular_cse import load,transpose,canonical
from audit_rect_tools import synth_local

def raw(W, n, pre, weight=2):
 order={};aliases=[];raw=[]
 for r in W:
    x,sgn=canonical(r)
    if x not in order:order[x]=len(raw);raw.append(x)
    aliases.append((order[x],sgn))
 def stage(W,n,variant,config):
    z=[f'{n} {len(W)} {config} {weight}']
    z.extend(str(len(r))+' '+ ' '.join(f'{a} {b}' for a,b in r) for r in W)
    x=subprocess.run([variant],input='\n'.join(z)+'\n',stdout=subprocess.PIPE,text=True,check=True)
    rr=x.stdout.splitlines();L,rows,keys=map(int,rr[0].split());assert rows==len(W)
    h=[tuple(map(int,t.split())) for t in rr[1:1+L]];Z=[list(map(int,t.split())) for t in rr[1+L:]]
    assert all(r[0]*2+1==len(r) for r in Z);return h,[list(zip(z[1::2],z[2::2])) for z in Z],keys
 H0,Q,_=stage(raw,n,'./cse_shift.run',str(pre))
 H1,Z,ks=stage(Q,n+len(H0),'./cse_ratio.run','2 -1')
 hh=H0+H1;H=[];A=0;M=set();need=set()
 R=[{j:1} for j in range(n)]
 for i,j,c,d in hh:R.append(synth_local(R,[(i,c),(j,d)]))
 Y=[synth_local(R,row) for row in Z]
 assert all(dict(r)=={i:s*v for i,v in Y[j].items()} for r,(j,s) in zip(W,aliases))
 def count(row):
    nonlocal A
    A+=len(row)-1
    for i,c in row:
        need.add(i)
        if abs(c)!=1:M.add((i,abs(c)))
 for row in Z:count(row)
 for h in range(len(hh)-1,-1,-1):
    if h+n in need:
        i,j,c,d=hh[h];count([(i,c),(j,d)]);H.append(h)
 ids={i:i for i in range(n)};ids.update({h+n:i+n for i,h in enumerate(reversed(H))})
 return dict(additions=A,scalars=len(M),ops=A+len(M),helpers=[(ids[hh[h][0]],ids[hh[h][1]],*hh[h][2:]) for h in reversed(H)],final_rows=[[(ids[i],c) for i,c in row] for row in Z],aliases=aliases,source_inputs=n,source_outputs=len(W),interned_pair_keys=ks,prepass=pre,pre_helpers_total=len(H0),pre_helpers_live=sum(h<len(H0) for h in H))

def run(shape):
 B=json.loads(Path(f'FOREST-{shape}-certificate.json').read_text());dims,r,Fs,w,file=load(shape)
 m,n,p=dims;res=[]
 for slot,(it,F,n0) in enumerate(zip(B['circuits'],Fs,(m*n,n*p,p*m))):
    o=it['orientation']=='transpose';nx=r if o else n0
    if o:F=transpose(F,n0)
    C=it['residual_circuit'];w0=[None]*len(F)
    for X,(k,s) in zip(F,it['forest_aliases']):w0[k]={i:s*c for i,c in X}
    Ws=[]
    for k,j,s,b in it['forest_tree']:
        w1=w0[k].copy()
        if j>=0:
            for i,c in w0[j].items():w1[i]=w1.get(i,0)-s*c
        Ws.append(tuple(sorted((i,c) for i,c in w1.items() if c)))
    chosen=C
    for shift in map(int,sys.argv[2:] or ['16','80','200']):
        x=raw(Ws,nx,shift)
        print(slot,shift,x['ops'],C['ops'],x['pre_helpers_total'],x['pre_helpers_live'],flush=True)
        if x['ops']<chosen['ops']:chosen=x
    out=it.copy();head=it['forest_head_adds'];off=(n0-r if o else 0)+(r-n0 if slot==2 else 0)
    out.update(residual_circuit=chosen,additions=chosen['additions']+head,scalars=chosen['scalars'],ops=chosen['ops']+head,matrix_source_additions=chosen['additions']+head+(n0-r if o else 0),matrix_source_scalars=chosen['scalars'],circuit_additions=chosen['additions']+head+off,circuit_ops=chosen['ops']+head+off)
    res.append(out)
 B['circuits']=res;A=sum(x['circuit_additions'] for x in res);S=B['weight_scalings']+sum(x['scalars'] for x in res)
 B['certified_ops']={k:v for k,v in zip(['additions','scalars','total_linear'],[A,S,A+S])}
 Path(f'SHIFT-FOREST-{shape}-certificate.json').write_text(json.dumps(B,separators=(',',':'))+'\n')
 print(B['certified_ops'])
if __name__=='__main__':run(sys.argv[1])
