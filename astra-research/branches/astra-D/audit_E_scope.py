"""Independent, rational and permissive comparison for E's two transported dimensions."""
from pathlib import Path
import csv, hashlib, json, math, re, subprocess, sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
RAW=ROOT/'.local/ref/renew'
E=HERE.parent/'astra-E'
data={}
tables={}
def source(name):
    if name not in data:
        raw=(RAW/name).read_bytes()
        data[name]=dict(sha256=hashlib.sha256(raw).hexdigest())
        if name.endswith('.tree'):
            d=json.loads(raw)
            assert not d['truncated']
            data[name]['commit']=d['sha']
        if name.endswith('.html'):
            return raw.decode()
        return json.loads(raw)
    raise RuntimeError('source replayed')
def put(name,k,n):
    if not n:return
    q=tuple(sorted(map(int,k)))
    assert len(q)==3 and min(q)>0 and 0<int(n)<=math.prod(q),(name,k,n)
    t=tables.setdefault(name,{})
    t[q]=min(t.get(q,math.prod(q)),int(n))
for k,vs in source('perminov.json').items():
    for ring,r in vs['ranks'].items():
        if ring in ('Q','Z','ZT'):put('Perminov-Q/Z',k.split('x'),r)
for x in source('solven.json')['schemes']:
    if set(x['fields'])&{'Q','Z','ZT'} and not x.get('commutative') and not x.get('border'):
        put('MatMulCatalog-noncommutative-Q/Z',x.get('format',[]),x.get('rank'))
for x in source('solven_docs_cited-bounds.json')['entries']:
    if set(x['field'].split('/'))&{'Q','Z'} and not x.get('commutative') and not x.get('border'):
        put('MatMulCatalog-cited-Q/Z',x.get('format',[]),x.get('rank'))
for x in source('solven_docs_derived-from-cited-bounds.json')['entries']:
    if x.get('format') and not x.get('commutative') and not x.get('border'):
        put('MatMulCatalog-derived-permissive',x.get('format',[]),x.get('rank'))
for x in source('avivorly_matmulcatalog-index.json')['schemes']:
    if x['class'] in ('Q','Z','ZT','rational','integer','dyadic'):put('Orly-Q/Z',x.get('format',[]),x.get('rank'))
for f in sorted(RAW.glob('gsidebottom_*_index.json')):
    for x in source(f.name):
        if x.get('ring') in ('rational','integer','dyadic'):
            put('Sidebottom-Q/Z',x['shape'],x['rank'])
for x in source('digest.json')['entries']:
    put('Lille-digest-permissive',x.get('format',[]),x.get('rank'))
hd=source('lille.html')
for a,b,c,r in re.findall(r'<tr id="(\d+)x(\d+)x(\d+)".*?data-col="fast_tensor_rank">\s*<a [^>]+>(\d+)</a>',hd):
    put('Lille-permissive',(a,b,c),r)
for f in ('gsidebottom','heht24-cyber','avivorly','aviv-stack','zortex','lita'):
    for el in source(f+'.tree')['tree']:
        path=el['path'].lower()
        if el['type']!='blob' or any(m in path for m in ['_mod_','_z2','_z3','_gf2','_gf3','_border','_commutative']):
            continue
        if not re.search(r'\.((json(\.gz)?)|npz|mpl|m|lean|plinopt|zst)$',path):continue
        for a,b,c,r in re.findall(r'(\d+)x(\d+)x(\d+)(?:_m?|[-_]r)(\d+)',path):
            if 0<int(r)<=int(a)*int(b)*int(c):put(f+'-filename-permissive',(a,b,c),r)
put('Wells-Z[1/3]',(7,7,9),313)
put('Quantavane-Q',(9,10,11),640)
put('Quantavane-Q',(9,11,11),708)
for rr in csv.DictReader(open(ROOT/'results.csv')):
    put('user-55-independent-exact',rr['format'].split('x'),int(rr['products']))
for N in range(8,129,2):
    K=(N**3+9*N*N+17*N+12)//3
    put('LITA-pinned-even-Q',(N,N,N),K)
    put('user-prior-parametric-first-two-cuts',(N-1,N,N),K-7*(N//2))
    put('user-prior-parametric-first-two-cuts',(N-2,N,N),K-16*(N//2)-1)
for N in range(9,32,2):put('LITA-published-odd-scope-Q',(N,N,N),(2*N**3+21*N*N+28*N-33)//6)
T=[(29,34,34),(31,36,36),(33,38,38),(7,7,9),(27,32,32),(13,14,14)]
def run(N,mode,pad, include_local, target=T):
    use=[k for k in sorted(tables) if (mode=='permissive' or 'permissive' not in k) and (include_local or 'user-' not in k)]
    if not include_local: assert all('user-' not in k for k in use)
    txt=''.join(f'{a} {b} {c} {v} {i+1}\n' for i,k in enumerate(use) for (a,b,c),v in tables[k].items())
    args=[str(HERE/'audit_E_close.run'),str(N)]+['pad' if pad else 'nopad']+['x'.join(map(str,k)) for k in target]
    obj=json.loads(subprocess.run(args,input=txt,text=True,capture_output=True,check=True).stdout)
    tree={}
    def decorate(t):
        a,b,c,s,*sub=t
        x=dict(shape=[a,b,c])
        if s>0:x['source']=use[s-1];x['count']=tables[use[s-1]].get((a,b,c),None)
        elif s==0:x['source']='naive';x['count']=a*b*c
        else:x['op']={-1:'crop',-2:'split',-3:'product'}[s];x['leaves']=[decorate(y) for y in sub]
        return x
    for target,(u,t) in zip((t for t in target if t[2]<=N),obj['rows'],strict=True):
        assert tuple(t[:3])==target
        tree['x'.join(map(str,target))]=dict(rank=u,comparison=decorate(t))
    return dict(cap=N, mode=mode, all_sources_may_crop_in=pad, include_55_and_formulas=include_local, rounds=obj['rounds'], result=tree)
if __name__=='__main__':
    runs=[run(N,mode,pad,local) for N in (36,40,48,64) for mode,pad,local in [('permissive',True,True),('Q/Z',True,True),('Q/Z',True,False)]]
    out={'sources':data,
         'direct':{str(x):{s:d[x] for s,d in tables.items() if x in d} for x in T},
         'direct_from_one_dominating_leaf':{str(x):sorted((r,s,k) for s,d in tables.items() for k,r in d.items() if all(a<=b for a,b in zip(x,k)))[:6] for x in T[:3]},
         'runs':runs}
    (HERE/'audit_E_closure_result.json').write_text(json.dumps(out,indent=2)+'\n')
    for k in runs:print(k['cap'],k['mode'],k['include_55_and_formulas'],{x:q['rank'] for x,q in k['result'].items()})
    print(out['direct_from_one_dominating_leaf'])
