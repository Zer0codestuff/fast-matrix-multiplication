from pathlib import Path
from copy import deepcopy
from math import log
import argparse, json,subprocess
import audit_E_scope as A
D=Path(__file__).resolve().parent
E=D.parent/'astra-E';C=D.parent/'astra-C'
N=128
def re(n):return (n**3+9*n*n+17*n+12)//3
def ro(d):return (8*d**3+54*d*d+76*d+9)//3
def seed_tables(expanded=False):
    for d in range(13,max(64,(N+9)//2)+1):
        m=2*d
        for s,q in [((m-5,m,m),39*d+19),((m-6,m,m),44*d+34),((m-5,m-1,m),46*d+14),((m-7,m,m),46*d+73),((m-8,m,m),49*d+118)]:
            A.put('earlier-E-C17',s,re(m)-q)
    for d in range(6,max(64,(N+9)//2)+1):
        m=2*d;A.put('E20', (m-5,m-1,m), re(m)-48*d-4)
    for d in range(13,max(64,(N+8)//2)+1):
        m=2*d;A.put('E32', (m-6,m-1,m), re(m)-60*d-7)
    for m in range(33,N+4,2):
        A.put('E34', (m,m,m), ro((m-1)//2))
    if expanded:
        for d in range(11,max(64,(N+9)//2)+1):
            m=2*d;R=re(m)
            for s,k in [((m-6,m,m),48*d+44),((m-7,m,m),54*d+66),((m-6,m-1,m),57*d+17)]:
                A.put('C26-C27',s,R-k)
        for f,x in json.loads((C/'C-FMM-17-final-summary.json').read_text())['certificates'].items():
            A.put('C17',f.split('x'),x['new'])
        A.put('C25-C26-specific',(22,28,28),9116)
        A.put('A209-integral',(7,7,9),313)
def addnew():
    for d in range(4,(N+3)//2+1):
        m=2*d;R=ro(d)
        A.put('E35', (m,m+1,m+1), R-2*d*(d+2)-1)
        A.put('E35', (m,m,m+1), R-4*d*(d+1)-3*d-1)
def run():
    T={k:v for k,v in A.tables.items()if 'permissive' not in k}
    text=''.join(f'{a} {b} {c} {v} {i}\n'for i,(k,V)in enumerate(sorted(T.items()),1)for (a,b,c),v in V.items())
    p=subprocess.run([str(D/'audit_E_close.run'),str(N),'pad','allranks'],input=text,text=True,stdout=subprocess.PIPE,check=True)
    return {tuple(s):v for *s,v in json.loads(p.stdout)}
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('out',type=Path);P.add_argument('--expanded',action='store_true');opt=P.parse_args()
    seed_tables(opt.expanded)
    old=run();print('done old',opt.expanded,len(old),flush=True);addnew();new=run();print('done new',flush=True)
    X=A.tables['E35'];W=[]
    for h,v in old.items():
        w=new[h];assert v>=w
        if w==v:continue
        W.append(dict(shape=h,prior=v,after=w,savings=v-w,is_direct=h in X and w==X[h]))
    W.sort(key=lambda t:(-t['savings'],t['shape']))
    J=json.loads((E/'E35-odd-defect-QZ-closure-cap128.json').read_text())
    traced={tuple(r['shape']):(r['prior'],r['with_E35'])for r in J['all']}
    same=[t for t in W if traced.get(t['shape'])==(t['prior'],t['after'])]
    known=sorted((r for r in X if r in old),key=lambda q:q)
    exp=lambda V:min((3*log(r)/log(a*b*c),(a,b,c),r)for (a,b,c),r in V.items() if a>1)
    direct_targets=[(32,32,33),(32,33,33),(46,46,47),(46,47,47),(99,99,126)]
    out=dict(cap=N,expanded=opt.expanded,sources=sorted(x for x in A.tables if 'permissive' not in x),improved=len(W),direct=sum(r['is_direct']for r in W),unchanged_exponent=exp(old)==exp(new),exponents=[exp(old),exp(new)],e_report_matching=len(same),nonmatching=len(W)-len(same),direct_points=[[*g,old[g],new[g]]for g in direct_targets],improvements=W)
    opt.out.write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items()if k!='improvements'},flush=True)
