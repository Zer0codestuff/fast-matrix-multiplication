"""E10 scoped rational benchmark: exact closure of dated local primary indexes."""
from pathlib import Path
from itertools import combinations_with_replacement
import gzip, json, csv, sys, re, math
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(ROOT))
import benchmarks as b


def walk(k,prov,seen=None):
    if seen is None:seen=set()
    if k in seen:return {'cycle_detected':k}
    q=prov[k];s=set(seen)|{k}
    if q.startswith('crop('):return {'shape':k,'crop_from':walk(tuple(map(int,q[5:-1].split('x'))),prov,s)}
    if re.fullmatch(r'\d+x\d+x\d+[+*]\d+x\d+x\d+',q):
        c='+' if '+' in q else '*';a,d=q.split(c)
        return {'shape':k,'op':c,'leaves':[walk(tuple(map(int,e.split('x'))),prov,s) for e in (a,d)]}
    return {'shape':k,'source':q}


def run(n=40,permissive=True):
    b.LIMIT=n;b.FORMATS=list(combinations_with_replacement(range(1,n+1),3))
    raw=ROOT/'.local/ref/renew'; public,meta=b.read_public(raw)
    catalogs={k:v for k,v in public.items() if k in ('perminov','lille','digest','solven')}
    if not permissive:
        public={k:v for k,v in public.items() if k in ('perminov','solven','wells')}
    cited={}
    for r in json.load(open(raw/'solven_docs_cited-bounds.json'))['entries']:
        if 'rank' in r and not r.get('commutative') and not r.get('border') and r.get('kind')!='border' and ('Q' in r.get('field','') or 'Z' in r.get('field','')):
            b.add(cited,r['format'],r['rank'])
    side={}
    for file in raw.glob('gsidebottom_*_index.json'):
        for r in json.load(open(file)):
            if r.get('ring') in ('rational','integer','dyadic') and (permissive or r.get('scheme_file')):
                b.add(side,r['shape'],r['rank'])
    local={}
    for r in csv.DictReader(open(ROOT/'results.csv')):
        b.add(local,r['format'].split('x'),int(r['products']))
    square={};cuts={}
    for a in range(2,min(n,32)+1):
        for c in range(a,min(n,32)+1):
            numerator=3*a*c+c
            b.add(cited,(2,a,c),(numerator+1)//2)
    for K in range(8,n+1,2):
        d=K//2;R=(K**3+9*K*K+17*K+12)//3
        b.add(square,(K,K,K),R)
        b.add(cuts,(K-1,K,K),R-7*d);b.add(cuts,(K-2,K,K),R-16*d-1)
    sources=public|{'sidebottom-explicit':side,'cited-characteristic-zero':cited,
                    'LITA-even-rational-formula':square,'FMM-existing-parametric-first-two-cuts':cuts,
                    'FMM-existing-exact':local}
    tab,pr=b.close(sources)
    rows=[]
    for k,j in (((29,34,34),16085),((31,36,36),18928),((33,38,38),22083)):
        if k[2]>n:continue
        rows.append(dict(format=k,ours=j,prior_closure=tab[k],difference=tab[k]-j,
                         direct_primary_catalogs={s:t.get(k) for s,t in catalogs.items()},
                         direct_from_any_input={s:t[k] for s,t in sources.items() if k in t},
                         comparison=walk(k,pr)))
    return dict(max_dimension=n,permissive_allow_unclassified_filename_bounds=permissive,
                source_sizes={s:len(t) for s,t in sources.items()},results=rows)


if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 40
    p=(sys.argv[2]=='permissive') if len(sys.argv)>2 else True
    print(json.dumps(run(n,p),indent=2))
