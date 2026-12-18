"""Reproduce the exact arithmetic crop/split portfolio on pinned local seed bounds."""
from __future__ import annotations
from dataclasses import dataclass, asdict
from itertools import permutations
from pathlib import Path
import argparse, gzip, hashlib, json, math, subprocess

HERE=Path(__file__).absolute().parent
@dataclass(frozen=True)
class Seed:
    shape:tuple
    rank:int
    S:int
    augmented:int
    tag:str
    source:str
    native_shape:tuple|None=None
    direct:tuple|None=None

def load(path): return json.loads((HERE/path).read_text())

def family(d,v):
    a=2*d
    if v=='E12':
        shape=(a-5,a,a);r=(8*d**3+36*d**2-83*d-42)//3; t=(666,-136)
    elif v=='B60':
        shape=(a-6,a,a-1);r=(8*d**3+36*d**2-110*d)//3-(12*d-1);t=(897,-78)
    elif v=='E20':
        shape=(a-5,a,a-1);r=(8*d**3+36*d**2-110*d)//3;t=(796,-41)
    else:
        R=(a**3+9*a*a+17*a+12)//3
        if v=='C26':shape=(a-6,a,a);r=R-48*d-44;t=(794,-624)
        elif v=='C27h':shape=(a-7,a,a);r=R-54*d-66;t=(845,-364)
        elif v=='C27m':shape=(a-6,a-1,a);r=R-57*d-17;t=(857,-621)
        else: raise ValueError(v)
    return shape,r,7*r-d**3+42*d*d+t[0]*d+t[1]

def direct_leaves():
    # Standalone literature leaves with a simple constructive cost: signs and
    # copies free, one nonunit scale per coefficient used, plus a fused product
    # coefficient folded into the third factor *before* counting direct maps.
    E=HERE.parent/'astra-E'
    for name in ('composition-leaf-3x3x6-m40-Q.txt.gz','composition-leaf-3x7x13-m203-Q.txt.gz'):
        p=E/name
        with gzip.open(p,'rt') as f:
            what,*h=next(f).split();assert what=='FMMQ1';a,b,c,r=map(int,h)
            n=0;D=[0]*3
            for line in f:
                z=list(map(int,line.split()));k=2;n+=1
                for m in range(3):
                    count=z[k];assert count>0;c0=z[k+2:k+1+2*count:2];assert len(c0)==count
                    if m<2:D[m]+=count-1+sum(abs(x)!=1 for x in c0)
                    else:D[m]+=count-1+sum(abs(x*z[0])!=z[1] for x in c0)
                    k+=1+2*count
                assert k==len(z)
        assert n==r
        yield name.removeprefix('composition-leaf-').split('-Q')[0],(a,b,c),r,tuple(D),str(p.relative_to(HERE.parent))

def pure_kron(one,two,p):
    _,a,r,c,_=one;_,b,s,d,_=two
    o=tuple(b[i] for i in p)
    # The third-factor index is directed, but its cost is invariant to transposing coordinates.
    j=[next(k for k in range(3) if {k,(k+1)%3}=={p[i],p[(i+1)%3]}) for i in range(3)]
    A=[a[i]*a[(i+1)%3] for i in range(3)]
    B=[o[i]*o[(i+1)%3] for i in range(3)]
    x=tuple(min(A[i]*d[j[i]]+s*c[i],B[i]*c[i]+r*d[j[i]]) for i in range(3))
    return tuple(a[i]*o[i] for i in range(3)),r*s,x

def seeds(N,specialized=False):
    ret=[]
    def add(shape,r,l,aug,tag,source,D=None):
        shape=tuple(map(int,shape.split('x') if isinstance(shape,str) else shape))
        if max(shape)<=N:
            assert l>=0 and r>0 and min(shape)>0 and type(l) is int
            assert not any(t.tag==tag for t in ret)
            S=l+shape[0]*shape[2]
            if D is not None:
                if len(D)==2:D=(*D,S-r-sum(D))
                assert sum(D)+r==S and min(D)>=0,(tag,D,S-r)
            ret.append(Seed(tuple(sorted(shape)),r,S,aug,tag,source,shape,D))
    sw=('SW2',(2,2,2),7,(4,4,4),'Winograd exact 2x2')
    s48=('R48',(4,4,4),48,(55,57,57),'sources/201_{L,R,P}.slp via slp_tools.py')
    small=[sw,s48,*direct_leaves()]
    for name,s,r,D,src in small:add(s,r,sum(D)+r-s[0]*s[2],0,name,src,D)
    # All staged SW2/R48 sequences, their m-way per-leg order permits combining
    # all combinations via the Pareto minimum for the same size, rank and axis.
    def seq(powers,target=[]):
        if not powers: yield target
        if powers>=1:yield from seq(powers-1,target+[sw])
        if powers>=2:yield from seq(powers-2,target+[s48])
    for k in range(2,N.bit_length()):
        p=2**k
        for i,sq in enumerate(seq(k)):
            cur=sq[0]
            for t in sq[1:]:
                shape,r,c=pure_kron(cur,t,(0,1,2))
                cur=(cur[0]+t[0],shape,r,c,cur[-1]+' + '+t[-1])
            name,shape,r,c,src=cur;assert shape==(p,p,p)
            add(shape,r,sum(c)+r-p*p,0,f'K{p}-{i}-{name}',src,c)
    # Include pairwise products of every literature leaf, with every inequivalent shape orientation.
    for i,one in enumerate(small):
        for j,two in enumerate(small[:i+1]):
            if i<2:continue
            for p in permutations(range(3)):
                shape,r,c=pure_kron(one,two,p)
                add(shape,r,sum(c)+r-shape[0]*shape[2],0,
                    f'Ksmall-{i}{j}-'+''.join(map(str,p)),one[-1]+' + '+two[-1],c)
    for d in range(11,N//2+2):
        for v in ('E12','E20','C26','C27h','C27m')+(('B60',) if specialized else ()):
            if d<13 and (v.startswith('E') or v=='B60'):continue
            shape,r,c=family(d,v)
            src={'E12':'E12-CUBIC-SAVING.md','E20':'E20-SUB-SEVEN-CIRCUIT.md','B60':'E20-BOUNDARY-COMPLETION.md'}.get(v,'C26-C27-SUB-SEVEN-CIRCUITS.md')
            add(shape,r,c,1,v+f'-d{d}-uniform',src)
    for name,key in [('B-FMM-STATUS.json','private_rectangular'),('B-C-JOINT-STATUS.json','joint')]:
        for t in load(name)[key]:add(t['shape'],t['products'],t['linear_total'],1,t['certificate'].removesuffix('.json'),name)
    doclist=sum([sorted(HERE.glob(x)) for x in (
        'E12-CONCRETE-CIRCUIT-*.json','E12*-FIXED-PORTFOLIO-*.json','WEIGHT-GAUGE-*.json','C26-CONCRETE-CIRCUIT-*.json','C26-FIXED-PORTFOLIO-*.json','E20-FIXED-PORTFOLIO-*.json',
        'REG512-E20-PORTFOLIO-TRACE-21x26x25-LANE-ADJOINT.json','E20-COMPOSED-39x43x53-PORTFOLIO.json')],[])
    for p in doclist:
        t=load(p)
        if all(x in t for x in ('shape','products','linear')):
            counts=t.get('phase_counts')
            if 'full_costs' in t:counts=t['full_costs'][t['best']]['split']
            D=None if not counts else tuple(x['A']+x['S'] for x in counts[:2])
            if 'source_linear' in t:D=tuple(t['source_linear'])
            if t.get('best') in t.get('modes',{}):
                a=t['modes'][t['best']].get('source_linear')
                if a:D=tuple(a)
            add(t['shape'],t['products'],min(t['linear'],t.get('deferred_linear',t['linear'])),1,p.stem,p.name,D)
    name='E20-COMPOSED-MIXED-LEAVES.json'
    for t in load(name)['variants']:
        add(t['shape'],t['products'],t['linear'],1,'E20-MIXED-'+'-'.join(t['tail_modes']),name)
    if specialized:
        for p in sorted(HERE.glob('CROP-COMPLETION-E20-d*-i*.json')):
            t=load(p).get('profile')
            if t:add(t['shape'],t['products'],t['linear'],1,p.stem,p.name,tuple(t['phase'][:2]))
        for p in sorted(list(HERE.glob('CROP-SPECIALIZED-*-merge.json'))+list(HERE.glob('CROP-SPECIALIZED-*-group.json'))):
            for i,t in enumerate(load(p)['profiles']):
                add(t['shape'],t['products'],t['linear'],1,p.stem+f'-{i}',p.name,tuple(t['phase'][:2]))
    return ret

def inflate(raw,N,anisotropic=False):
    for w in raw:
        for b in range(2,N//max(w.shape)+1):
            # Tensor with the b×b classical scheme: r b³ products, each
            # old linear gate is elementwise, and r inner post-additions.
            yield Seed(tuple(b*i for i in w.shape),w.rank*b**3,
                       b*b*(w.S+(b-1)*w.rank),w.augmented,f'b{b}-{w.tag}',
                       f'{w.tag} ⊗ classical ⟨{b},{b},{b}⟩')
        if not anisotropic:continue
        sizes=w.native_shape
        ranges=[range(2,min(N//x,12)+1) for x in sizes]
        from itertools import product
        for x,y,z in product(*ranges):
            if (max(x,y,z)>2*min(x,y,z)) or x==y==z:continue
            shape=tuple(i*j for i,j in zip(sizes,(x,y,z)))
            if w.direct:
                D=sum(i*j for i,j in zip(w.direct,(x*y,y*z,z*x)))
            else:
                D=max(x*y,y*z,z*x)*(w.S-w.rank)
            R=x*y*z*w.rank
            yield Seed(tuple(sorted(shape)),R,R+D,w.augmented,f't{x}x{y}x{z}-{w.tag}',
                       f'{w.tag} ⊗ classical ⟨{x},{y},{z}⟩')

def replay(lines,q,pool):
    op,sa,sb,sc,*tail=next(lines).split()
    shape=(int(sa),int(sb),int(sc));assert shape==tuple(sorted(q))
    if op=='CLASSIC':
        r=math.prod(shape);return r,r,dict(op=op,shape=shape)
    if op=='SEED':
        tag,=tail;s=pool[tag];assert all(x<=a for x,a in zip(shape,s.shape))
        return s.rank,s.S,dict(op=op,shape=shape,tag=tag,cropped=shape!=s.shape)
    axis,z=map(int,tail);assert op=='SPLIT' and 0<=axis<=2 and 0<z<=shape[axis]//2
    a,b=list(shape),list(shape);a[axis]=z;b[axis]-=z
    r,s,t0=replay(lines,a,pool);u,v,t1=replay(lines,b,pool)
    return r+u,s+v,dict(op=op,shape=shape,axis=axis,at=z,first=t0,second=t1)

def run(N,b,pool,queries):
    seeds_text='\n'.join(' '.join(map(str,(*s.shape,s.rank,s.S,s.augmented,s.tag))) for s in pool.values())
    query_text='\n'.join(' '.join(map(str,q)) for q in queries)
    st=f'{len(pool)}\n{seeds_text}\n{len(queries)}\n{query_text}\n'
    cmd=[str(HERE/'arithmetic_crop_split.run'),str(N),str(b)]
    text=subprocess.run(cmd,input=st,text=True,stdout=subprocess.PIPE,check=True)
    lines=iter(text.stdout.splitlines());out=dict(top=[],details=[],seed_gap=[])
    for line in lines:
        op,*u=line.split()
        if op=='SEEDGAP':
            tag,d,s,r=u;out['seed_gap'].append(dict(tag=tag,gap=int(d),reference=int(s),parts_per_billion=int(r)));continue
        vals=list(map(int,u))
        if op=='SUMMARY':
            n,B,count,delta=vals;assert n==N and B==b
            out.update(improved=count,volume=math.comb(N+2,3),total_normalized_saving=delta)
        elif op=='TOP':
            a,n,c,d,k,k0,r,l=vals;out['top'].append(dict(shape=(a,n,c),saving=d,norm=k,reference=k0,rank=r,linear=l))
        elif op=='QUERY':
            a,n,c,r,l,k,k0=vals;s=(a,n,c)
            rr,S,witness=replay(lines,s,pool);assert (rr,S)==(r,l+a*c)
            assert k==(2*b-1)*r+S and k<=k0<=2*b*a*n*c
            assert next(lines)=='END'
            out['details'].append(dict(shape=s,rank=r,linear=l,norm=k,reference=k0,
                true_scalar=k*b*b-a*c*b*b,true_scalar_reference=k0*b*b-a*c*b*b,witness=witness))
        else:raise ValueError(line)
    assert len(out['details'])==len(queries)
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser(__doc__);p.add_argument('--cap',type=int,default=128)
    p.add_argument('--blocks',nargs='+',type=int,default=[1,2,3,4,5,7,12])
    p.add_argument('--out',default='ARITHMETIC-CROP-SPLIT.json')
    p.add_argument('--adaptive',action='store_true')
    p.add_argument('--anisotropic',action='store_true')
    p.add_argument('--specialized',action='store_true')
    args=p.parse_args();N=args.cap
    assert not args.anisotropic or args.adaptive
    raw=seeds(N,args.specialized)
    pool={s.tag:s for s in (raw+list(inflate(raw,N,args.anisotropic)) if args.adaptive else raw)}
    default=[(13,14,14),(14,16,16),(21,26,25),(22,28,28),(34,39,40),(39,43,53),(49,54,53),
             (77,82,81),(64,64,64),(84,84,84),(96,96,96),(100,108,116),(121,126,125),(128,128,128),(N,N,N)]
    if args.adaptive:
        default.extend(((156,172,212),(154,164,162),(198,252,252),(210,240,240),(210,224,225),(232,238,238),
                        (236,236,236),(241,246,246),(248,248,248),(250,252,252),(256,256,256)))
    queries=list(dict.fromkeys(q for q in default if max(q)<=N))
    out=dict(cap=N,adaptive_physical_tiles=args.adaptive,anisotropic=args.anisotropic,specialized=args.specialized,seed_count=len(pool),seeds={t:asdict(s) for t,s in pool.items()},blocks={})
    out['cxx_sha256']=hashlib.sha256((HERE/'arithmetic_crop_split.cpp').read_bytes()).hexdigest()
    for b in ([1] if args.adaptive else args.blocks):
        doc=run(N,b,pool,queries)
        for q in doc['top'][:5]:
            if q['shape'] not in queries:queries.append(q['shape'])
        if len(doc['details'])<len(queries):doc=run(N,b,pool,queries)
        out['blocks'][b]=doc
        print(b,doc['improved'],doc['volume'],doc['total_normalized_saving'],doc['top'][:1],flush=True)
    payload=json.dumps(out,separators=(',',':'))+'\n'
    if args.out.endswith('.gz'):
        (HERE/args.out).write_bytes(gzip.compress(payload.encode(),mtime=0))
    else:(HERE/args.out).write_text(payload)
