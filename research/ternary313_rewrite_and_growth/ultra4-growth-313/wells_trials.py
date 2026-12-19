"""Finite engineering comparison, using the literal public factors rather than a different
per-term gauge of the same rank decomposition. Positive basis gauges are separate panels."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,subprocess,sys
from statistics import median
from wells import check
from gauge import coord,DIMS
P=Path(__file__).parent
def readsrc(f):
    b=f.read_bytes();assert hashlib.sha256(b).hexdigest()==json.loads((P/'upstream313.json').read_text())['upstream_sha256']
    s=json.loads(b);return [[list(map(Q,row)) for row in s[k]] for k in ('u','v','w')]
def localrun(T,hs):
    inp=' '.join(map(str,[len(hs),*[str(float(t)) for m in T for v in m for t in v],*hs]))+'\n'
    c=subprocess.run([str(P/'float32-general')],input=inp,text=True,capture_output=True,check=True)
    return [[int(f),int(s),float(a),float(b),float(cl)] for f,s,a,b,cl in [l.split() for l in c.stdout.splitlines()]]
def scales(T,x):
    sc=[[Q(1)]+[x[coord(k,i)] for i in range(1,n)] for k,n in enumerate(DIMS)]
    return [[[a*sc[k][j//DIMS[(k+1)%3]]/sc[(k+1)%3][j%DIMS[(k+1)%3]] for j,a in enumerate(v)] for v in T[k]] for k in range(3)]
def phases(W):
    L=[[sum(map(abs,u))*sum(map(abs,v))*abs(a) for a in w] for u,v,w in zip(*W)]
    # Search only: round the nonnegative weights on a 1/100 grid.
    # Final measured outcomes below use the original unfudged coefficient matrices.
    vals=[round(100*t) for row in L for t in row]
    inp=' '.join(map(str,[313,*vals]))+'\n'
    c=subprocess.run([str(P/'phase'),'73','100000'],input=inp,text=True,capture_output=True,check=True)
    hs=list(map(int,c.stdout.splitlines()[1].split()));assert len(hs)==313 and all(0<=j<63 for j in hs)
    return hs
def one(f,stored=None,dense=False):
    T=readsrc(f);new=json.loads((P/'trials313.json').read_text())['panel']
    out={};settings=[('native',T),('continuous_diagonal_candidate',scales(T,[Q(*q) for q in json.loads((P/'wells313.json').read_text())['gauges']]))]
    if dense:
        from dense_probe import act
        doc=json.loads((P/'dense_wells313.json').read_text())
        for m in doc['moves']:act(T,*m)
        settings=[('integer_shears_plus_diagonal_candidate',scales(T,[Q(*q) for q in doc['gauges']]))]
    for k,W in settings:
        hs=phases(W) if stored is None else stored[k]["Wells_shifts"];rows=localrun(W,hs)
        group={};paired=[]
        for (f,n,a,p,cl),(ff,nn,ours,phase,cl2) in zip(rows,new):
            assert f==ff and n==nn and cl==cl2
            paired.append([f,n,a,p,ours,phase,cl])
        for family in range(1,5):
            cases=[(wp,ours,ph) for f,n,w,wp,ours,ph,c in paired if f==family]
            rat=sorted(ph/w for w,ours,ph in cases)
            group[str(family)]={'phase_error_lower_than_Wells':sum(ph<w for w,ours,ph in cases),'phase_error_higher_than_Wells':sum(ph>w for w,ours,ph in cases),'median_phase_over_Wells':median(rat)}
        out[k]={'columns':['family','seed','Wells_stationary','Wells_phase','ternary_stationary','ternary_phase','direct_float32'],'rows':paired,'stats':group,'Wells_shifts':hs}
    return out
if __name__=='__main__':
    f=Path(sys.argv[2]);test='--verify' in sys.argv[3:]
    saved=json.loads(f.read_text()) if test else None
    d=one(Path(sys.argv[1]),saved,dense="--dense" in sys.argv[3:])
    if test:assert d==saved;print('verified Wells binary32 panels')
    else:f.write_text(json.dumps(d,indent=2)+'\n');print({k:x['stats'] for k,x in d.items()})
