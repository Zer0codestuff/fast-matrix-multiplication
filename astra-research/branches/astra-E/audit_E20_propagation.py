"""Finite catalogue closure before/after E20, measuring all induced shapes."""
from collections import Counter
import gzip,hashlib,json,math,sys,subprocess
from pathlib import Path
from time import perf_counter
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-D'))
import audit_E_scope as D
from compare_six_cut_closure import rank

NEW='E20-closed-Q-family'
PRI='previous-Astra-E-C17-proven-Q'

def seeds(N):
    for d in range(13,max(64,(N+9)//2)+1):
        n=2*d
        for s,k in [((n-5,n,n),39*d+19),((n-6,n,n),44*d+34),((n-5,n-1,n),46*d+14),((n-7,n,n),46*d+73),((n-8,n,n),49*d+118)]:
            D.put(PRI,s,rank(d)-k)
    W={}
    for d in range(6,max(64,(N+9)//2)+1):
        n=2*d;t=(n-5,n-1,n);W[t]=rank(d)-48*d-4
    return W

def allranks(N,pad,include,permissive=False):
    tabs={k:v for k,v in D.tables.items() if permissive or 'permissive' not in k}
    use=sorted(tabs)
    D0=''.join(f'{a} {b} {c} {v} {i+1}\n' for i,k in enumerate(use) for (a,b,c),v in tabs[k].items() if v <= N**3 or max(a,b,c)<=N)
    src=HERE/'E-propagation-close'
    p=subprocess.run([str(src),str(N),'pad' if pad else 'nopad','allranks'],input=D0,text=True,capture_output=True,check=True)
    X=json.loads(p.stdout);return {tuple(t):r for *t,r in X}

def classify(obj):
    s=obj.get('source')
    if s:return s==NEW,Counter()
    xs=[classify(x) for x in obj.get('leaves',[])];q=any(a for a,C in xs);T=sum((C for a,C in xs),Counter())
    if q:T[obj['op']]+=1
    return q,T

def run(N):
    t0=perf_counter();X=seeds(N);D.tables.pop(NEW,None);B=allranks(N,True,False)
    print(N,'old',len(B),round(perf_counter()-t0,1),flush=True)
    D.tables[NEW]=X;A=allranks(N,True,True)
    P=[]
    for t,b in B.items():
        a=A[t];assert a<=b
        if a<b:
            P.append(dict(shape=t,prior=b,with_E20=a,savings=b-a,direct_seed=X.get(t),percent=round(100*(b-a)/b,6),sizes=math.prod(t)))
    P.sort(key=lambda x:(-x['savings'],x['shape']))
    assert P
    def exp(t,b):return 3*math.log(b)/math.log(math.prod(t))
    def expo(table,src):
        t,b=min(((t,b) for t,b in table.items() if t[0]>1 and src(t,b)),key=lambda q:exp(*q));return dict(shape=t,products=b,cyclic_tensor_power_exponent=exp(t,b))
    out=dict(cap=N,scope='dated strict noncommutative Q/Z catalogues plus local preexisting Q work and E12–E16 (including C17), before and after E20 only; split/product/permutation/crop; padded leaf allowance',count=len(A),improved=len(P),direct_improved=sum(x['direct_seed']==x['with_E20'] for x in P),not_original_E20_shape=sum(x['direct_seed'] is None for x in P),lowest_exponents_before_after=[expo(T,lambda t,b:True) for T in (B,A)],lowest_exponents_largest_axis_ge20_before_after=[expo(T,lambda t,b:t[2]>=20) for T in (B,A)],improvements=P)
    # Provenance only for improvement cases. Batches keep shell environments irrelevant.
    K={}
    for u in range(0,len(P),100):
        G=[tuple(q['shape']) for q in P[u:u+100]]
        C=D.run(N,'Q/Z',True,True,G)
        for t in G:
            q=C['result']['x'.join(map(str,t))];assert q['rank']==A[t]
            k,C0=classify(q['comparison']);assert k,(t,q)
            K[t]=(dict(C0),q['comparison'])
    for p in P:
        x,H=K[tuple(p['shape'])];p['new_operations']=x;p['provenance']=H
    out['through_split_or_product']=sum(bool(p['new_operations'].get('split',0)+p['new_operations'].get('product',0)) for p in P)
    out['through_product']=sum(bool(p['new_operations'].get('product',0)) for p in P)
    dest=HERE/f'E20-full-propagation-cap{N}.json'
    dest.write_text(json.dumps(out,indent=2))
    print({k:v for k,v in out.items() if k!='improvements'},flush=True)
    for p in P[:7]:print({k:v for k,v in p.items() if k!='provenance'},flush=True)
    print('seconds',round(perf_counter()-t0,1),flush=True)

if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 64)
