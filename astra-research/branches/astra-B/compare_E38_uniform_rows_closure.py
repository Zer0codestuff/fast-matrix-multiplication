"""Uniform E38 clean-gamma/physical/cubic closure against the same prior cubic seeds."""
from pathlib import Path
import sys,subprocess,json,time
from math import comb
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
            base=r-4*d*(d+1)-6*d-2
            for k in range(1,d-3):
                q=(n-1-k,n-1,n);prior=base-k*(5*d+4)-4*comb(k,2)-2*comb(k,3)
                if k==1:prior-=d-1
                D.put('E38-prior-cubic-or-E37-full',(q),prior)
                if n<=cap:native.append((q,base-k*(6*d+4)-4*comb(k,2)-2*comb(k,3),prior))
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
    for q,r,_ in native:D.put('B-E38-clean-gamma-fill-cubic',q,r)
    Y=close();impr=[(*q,v,Y[q]) for q,v in X.items() if Y[q]<v];records=[(*q,X[q],Y[q],r,prior) for q,r,prior in native if X[q]>r]
    Q=dict(cap=cap,formats=len(X),scope='Pinned D Q/Z + E34, stronger E35, full standard E37, E38 multi-shear with 2C(k,3) cubic dependencies and even E/C/B; excludes E39 and fresh nonlocal families.',native_improvements=records,
           improved=len(impr),rank_savings=sum(b-a for *q,b,a in impr),greatest=sorted(impr,key=lambda x:x[-2]-x[-1],reverse=True)[:10],all_improvements=impr,seconds=time.monotonic()-start)
    (HERE/f'E38-CLEAN-GAMMA-ROW-CLOSURE-{cap}.json').write_text(json.dumps(Q,indent=2)+'\n');print({k:v for k,v in Q.items() if k not in ('native_improvements','all_improvements')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
