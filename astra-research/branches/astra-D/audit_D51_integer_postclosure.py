"""Apply identical ordinary closure on both sides of D51's 27 validated seed recipes."""
from pathlib import Path
import subprocess,json,time
D=Path(__file__).resolve().parent;N=48
Q=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
A=dict(zip(Q,map(int,(D/'audit_D51_integer-closure-two-level-cap48.txt').read_text().split()),strict=True))
I=json.loads((D/'audit_D51_integer_multilevel_retarget_cap48_result.json').read_text())['improvements']
def close(V):
 c=''.join(f'{a} {b} {c} {x} 1\n'for (a,b,c),x in V.items());z=subprocess.check_output([str(D/'audit_E_close.run'),str(N),'pad','allranks'],input=c,text=True)
 return {tuple(u[:3]):u[3]for u in json.loads(z)}
assert close(A)==A
B=A.copy()
for z in I:
 q=tuple(z['shape']);assert B[q]==z['old'];B[q]=z['new']
B=close(B);T=sorted([(r-B[q],q,r,B[q])for q,r in A.items()if B[q]<r],reverse=True)
P=dict(cap=N,scope='same ordinary crop/direct-sum/Kronecker fixed point before and after the 27 already verified D51 integer capped seed recipes; no larger ring or independent artifact count claim',seed_count=len(I),closed_count=len(T),largest=T[:25],full=T)
(D/'audit_D51_integer_postclosure_result.json').write_text(json.dumps(P,indent=2)+'\n');print({k:v if k!='largest'else v[:8]for k,v in P.items()if k!='full'},flush=True)
