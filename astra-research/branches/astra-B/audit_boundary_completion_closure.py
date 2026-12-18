"""Compare the E20 boundary completion with the pinned rational local closure."""
from pathlib import Path
import gzip,json,re,sys,subprocess
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-D'))
import audit_E_scope as D

def raw(d):N=2*d;return (N**3+9*N*N+17*N+12)//3

def run(N,extra=0):
    for d in range(11,N//2+2):
        n=2*d;R=raw(d)
        for s,k in (((n-6,n,n),48*d+44),((n-7,n,n),54*d+66),((n-6,n-1,n),57*d+17)):
            D.put('C26/C27 symbolic Q',s,R-k)
        if d>=13:
            for s,k in (((n-5,n,n),39*d+19),((n-6,n,n),44*d+34),((n-5,n-1,n),48*d+4),
                        ((n-7,n,n),46*d+73),((n-8,n,n),49*d+118)):
                D.put('E12/E16/E20 symbolic Q',s,R-k)
    for branch in ('astra-C','astra-E'):
        for p in (HERE.parent/branch).glob('*_Q*.txt.gz'):
            with gzip.open(p,'rt') as f:
                h=next(f).split()
                if len(h)!=5 or h[0]!='FMMQ1':continue
                a,b,c,r=map(int,h[1:]);D.put(f'{branch} local FMMQ1 (includes unverified drafts)',(a,b,c),r)
    def close():
        names=[k for k in sorted(D.tables) if 'permissive' not in k]
        data=''.join(f'{a} {b} {c} {r} {i+1}\n' for i,n in enumerate(names) for (a,b,c),r in D.tables[n].items())
        s=subprocess.run([str(D.HERE/'audit_E_close.run'),str(N),'pad','allranks'],input=data,text=True,stdout=subprocess.PIPE,check=True)
        return {tuple(u[:3]):u[3] for u in json.loads(s.stdout)}
    before=close()
    for d in range(13,N//2+2):
        n=2*d;D.put('B uniform boundary completion symbolic Q',(n-6,n-1,n),raw(d)-60*d-3-extra)
    after=close();rows=[];fam=[]
    for q,r in sorted(before.items()):
        s=after[q]
        if q[0]+6==q[2] and q[1]+1==q[2] and q[2]>=26 and q[2]%2==0:
            fam.append(dict(shape=q,prior=r,new=s,saving=r-s,witness=raw(q[2]//2)-30*q[2]-3-extra))
        if s<r:rows.append(dict(shape=q,prior=r,new=s,saving=r-s))
    P=dict(cap=N,extra_pivots=extra,scope='D Q/Z pinned + local previous user + all named C/E rational FMMQ1 including drafts + E12-E20 and C26/C27 uniform',
           improvement_count=len(rows),sum_saving=sum(q['saving'] for q in rows),family=fam,rows=rows)
    (HERE/(f'E20-BOUNDARY-COMPLETION-RANK-CLOSURE-{N}'+(f'-plus{extra}' if extra else '')+'.json')).write_text(json.dumps(P,separators=(',',':'))+'\n')
    print({k:v for k,v in P.items() if k!='rows'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 64,int(sys.argv[2]) if len(sys.argv)>2 else 0)
