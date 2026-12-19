"""Scope full E37 A-row fill against a pinned closure already containing d−2 pivots."""
from pathlib import Path
import sys,subprocess,json,time
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-D'))
import audit_E_scope as D

def run(cap):
    start=time.monotonic();native=[]
    for d in range(4,cap//2+2):
        n=2*d+1;r=(8*d**3+54*d*d+76*d+9)//3
        D.put('E34-odd-uniform',(n,n,n),r)
        D.put('E35-strong-one',(n-1,n,n),r-2*d*(d+1)-4*d-1)
        D.put('E35-strong-two',(n-1,n-1,n),r-4*d*(d+1)-6*d-2)
        if d>=5:
            q=(n-2,n-1,n);u=r-4*d*d-16*d-4;D.put('E37-old-dminus2',q,u)
            if n<=cap:native.append((q,u-1))
        if d>=13:
            N=2*d;R=(N**3+9*N*N+17*N+12)//3
            for q,v in (
                ((N-6,N,N),48*d+44),((N-7,N,N),54*d+66),((N-5,N,N),39*d+19),((N-5,N-1,N),48*d+4),((N-6,N-1,N),60*d+7),((N-8,N,N),49*d+118)):
                D.put('even-E/C/B',q,R-v)
    def close():
        K=[k for k in sorted(D.tables) if 'permissive' not in k]
        text=''.join(f'{a} {b} {c} {r} {i+1}\n' for i,k in enumerate(K) for (a,b,c),r in D.tables[k].items())
        Z=json.loads(subprocess.run([str(D.HERE/'audit_E_close.run'),str(cap),'pad','allranks'],input=text,text=True,capture_output=True,check=True).stdout)
        return {tuple(u[:3]):u[3] for u in Z}
    X=close()
    for q,r in native:D.put('B-E37-dminus1-row-fill',q,r)
    Y=close();impr=[(*q,v,Y[q]) for q,v in X.items() if Y[q]<v];records=[(*q,X[q],Y[q],r) for q,r in native if X[q]>r]
    Q=dict(cap=cap,formats=len(X),scope='Pinned D exact Q/Z closure + E34+strong E35+E37 uniform d−2 and even E/B/C, excludes concurrent E38.',native_improvements=records,
           improved=len(impr),rank_savings=sum(b-a for *q,b,a in impr),greatest=sorted(impr,key=lambda x:x[-2]-x[-1],reverse=True)[:10],all_improvements=impr,seconds=time.monotonic()-start)
    (HERE/f'E37-ODD-ROW-CLOSURE-{cap}.json').write_text(json.dumps(Q,indent=2)+'\n');print({k:v for k,v in Q.items() if k not in ('native_improvements','all_improvements')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
