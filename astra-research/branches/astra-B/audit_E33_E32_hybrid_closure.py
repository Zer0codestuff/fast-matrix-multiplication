"""Audit the nonlocal E33 replacement with six rebates absorbed per ordinary arc."""
from pathlib import Path
import json,sys,subprocess
from math import comb
from sympy import Symbol,expand
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-D'))
import audit_E_scope as D
def L(n):return (n**3+9*n*n+17*n+12)//3
def native(m):return L(2*m+12)-60*(m+6)-7
def trace(m):
    n=m//2;assert n%2==0 and n>=26
    return 48*L(n)-120*n+120
def hybrid(m):return native(m)-16*comb(m,3)+trace(m)+12*m*(m-1)

def run(cap):
    Q=json.loads((HERE/'E33-REBATE-EDGE-PAIR-ABSORPTION.json').read_text())
    J=[set(q['edge_support']) for q in Q['records']];assert len(set.union(*J))==sum(map(len,J))==12
    m=Symbol('m');d=m+6;n=2*d
    L0=(n**3+9*n*n+17*n+12)/3-60*d-7
    hybrid_poly=expand(L0-(8*m*(m-1)*(m-2))/3+2*m**3+48*m*m+64*m+312)
    assert hybrid_poly==2*m**3+116*m*m+442*m+1025
    for d in range(11,cap//2+2):
        N=2*d;R=L(N)
        for s,k in (((N-6,N,N),48*d+44),((N-7,N,N),54*d+66),((N-6,N-1,N),57*d+17)):
            D.put('C26-C27-symbolic',s,R-k)
        if d>=13:
            for s,k in (((N-5,N,N),39*d+19),((N-5,N-1,N),48*d+4),
                        ((N-6,N-1,N),60*d+7),((N-7,N,N),46*d+73),((N-8,N,N),49*d+118)):
                D.put('E20-E32-symbolic',s,R-k)
    for d in range(13,cap//2):
        n=2*d+1;r=(2*n**3+21*n*n+28*n-33)//6
        D.put('E34-odd-uniform',(n,n,n),r)
        D.put('E35-odd-special-X-uniform',(n-1,n,n),r-2*d*(d+2))
    def close():
        names=[k for k in sorted(D.tables) if 'permissive' not in k]
        txt=''.join(f'{a} {b} {c} {r} {i+1}\n' for i,n in enumerate(names) for (a,b,c),r in D.tables[n].items())
        s=subprocess.run([str(D.HERE/'audit_E_close.run'),str(cap),'pad','allranks'],input=txt,text=True,stdout=subprocess.PIPE,check=True)
        return {tuple(u[:3]):u[3] for u in json.loads(s.stdout)}
    before=close();rows=[]
    for m in range(52,cap//2-5,4):
        q=(2*m+6,2*m+11,2*m+12);u=hybrid(m);b=before[q]
        rows.append(dict(m=m,shape=q,native_E32=native(m),before=b,hybrid=u,relative_native=native(m)-u,relative_closure=b-u))
        D.put('E33-E32-three-shifts-hybrid',q,u)
    after=close();impr=[(*q,b,after[q]) for q,b in before.items() if after[q]<b]
    Z=dict(cap=cap,scope='pinned D Q/Z + E20/E32/C26/C27/E34/E35 uniform, no other recent E35 drafts',
            full_format_bound=str(hybrid_poly),rows=rows,winning_fused=[v for v in rows if v['relative_closure']>0],
            global_improvements=impr,total_reduction=sum(b-a for *q,b,a in impr))
    (HERE/f'E33-E32-HYBRID-CLOSURE-{cap}.json').write_text(json.dumps(Z,indent=2)+'\n')
    print({k:v if k!='rows' else v[-9:] for k,v in Z.items() if k!='global_improvements'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 208)
