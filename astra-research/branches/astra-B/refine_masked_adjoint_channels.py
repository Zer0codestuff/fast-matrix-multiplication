"""Keep exact rational channels separate through linear gates when it saves gates."""
from pathlib import Path
from fractions import Fraction as F
import gzip,sys,json,time
from e12_circuit import Tape
from evaluate_mod_fmm import live
from complete_fmm_crop import rows
from exact_linear_tape_quotient import quotient
from optimize_masked_E35_tape_adjoint import decode,gauge,pack

def synth(C,out,W,zero_outputs=(),kind='carry-S',root='small',fused_terminal=False):
 A=Tape(len(W));z=A.zero;M=[None]*len(C.code)
 def inc(i,q,v):
    if i and v.x:
      j=abs(i);T=M[j]
      if T is None:M[j]=T={}
      T[q]=T.get(q,z)+(v if i>0 else -v)
 def score(p):return (max(p.numerator,p.denominator),p.numerator+p.denominator,p)
 for r,(i,q)in enumerate(zip(out,W,strict=True)):inc(i,abs(q),A.atom(r)*(1 if q>0 else -1))
 for i in range(len(C.code)-1,C.n,-1):
    m=M[i]
    if m is None:continue
    L=[(q,v)for q,v in m.items()if v.x]
    if not L:continue
    k,x,y=C.code[i]
    if k=='S':
        for q,v in L:inc(x,q*y,v)
    elif kind=='carry-S-A2' and len(L)==2:
        for q,v in L:inc(x,q,v);inc(y,q,v)
    elif kind=='carry-S-A3' and len(L)<=3:
        for q,v in L:inc(x,q,v);inc(y,q,v)
    else:
        h=F(1) if root=='one' and len(L)>1 or 1 in m else min((q for q,v in L),key=score)
        v=sum(v*(q/h)for q,v in L);inc(x,h,v);inc(y,h,v)
 R=[]
 for i in range(1,C.n+1):
    m=M[i]
    if m is None:assert i-1 in zero_outputs;R.append(z.x);continue
    assert i-1 not in zero_outputs
    L=[(q,v)for q,v in m.items()if v.x];h=F(1)if not fused_terminal or not L or 1 in m else min((q for q,v in L),key=score)
    R.append((sum((q/h)*v for q,v in L)*h).x)
 return A,R

def run(fname):
 p=Path(fname);t0=time.monotonic();D=json.loads(gzip.open(p,'rt').read());prev=decode(D['out']);old=json.loads(gzip.open(p.with_name(D['verified_source_tape']),'rt').read());T,O=zip(*(decode(q)for q in old['phases']));H=tuple(D['masks'][2]);reference=rows(prev[0]);best=None;scan=[]
 policies=sorted({tuple(x[0])for x in sorted(D['scanned'],key=lambda x:x[2])[:12]}|{tuple(D['terminal_policy'])});F0=[tuple(gauge(Q,R,mode)for mode in (0,1))for Q,R in zip(T,O,strict=True)]
 for P in policies:
    Q,W=zip(*(F0[k][g]for k,g in enumerate(P)),strict=True);wt=tuple(a*b*c for a,b,c in zip(*W,strict=True));src=sum(sum(live(T[k],Q[k])[1].values())for k in (0,1))
    for kind in ('carry-S','carry-S-A2','carry-S-A3'):
      for root in ('small','one'):
       for fused in (False,True):
        R,X=synth(T[2],Q[2],wt,H,kind,root,fused);cost=src+sum(live(R,X)[1].values());scan.append((P,kind,root,fused,cost))
        if best is None or cost<best[0]:best=cost,P,Q,R,X,kind,root,fused
 V=[(D['linear'],tuple(D['terminal_policy']),tuple(tuple(decode(D[k])[1])for k in ('A','B')),prev[0],prev[1],'prior','prior',False)];V.append(best)
 winning=None
 for cost,P,Q,R,X,kind,root,fused in V:
   for tag in ('none','signed','projective'):
      J,K=(R,X)if tag=='none'else quotient(R,X,tag=='projective')[:2];src=sum(sum(live(T[k],F0[k][P[k]][0])[1].values())for k in(0,1));new=src+sum(live(J,K)[1].values());scan.append((P,kind,tag,fused,new))
      if winning is None or new<winning[0]:winning=new,P,J,K,kind,root,fused,tag
 n,P,R,X,kind,root,fused,tag=winning
 V=[pack(T[k],F0[k][P[k]][0])for k in(0,1)]+[pack(R,X)];J=dict(D,linear=n,prior=D['linear'],terminal_policy=P,A=V[0][0],B=V[1][0],out=V[2][0],counts=[q[1]for q in V],delayed_kind=kind,delayed_root=root,terminal_factored=fused,output_cse=tag,scan=scan,seconds=time.monotonic()-t0)
 # The external audit compares every normalized tensor factor/weight directly.
 dest=p.with_name(p.name.removesuffix('.json.gz')+'-delayed.json.gz');
 with gzip.GzipFile(filename=dest,mode='wb',mtime=0,compresslevel=3)as z:z.write(json.dumps(J,separators=(',',':')).encode())
 print({k:J[k]for k in ('shape','products','prior','linear','terminal_policy','delayed_kind','delayed_root','terminal_factored','output_cse','seconds')},dest.name,flush=True)
if __name__=='__main__':run(sys.argv[1])
