"""One-level signed-Gram terminal-state bounds on the 63-state ternary 313 controller."""
from verify import *
import hashlib,gzip
def run():
    old=P.parent/'ultra4-growth-313'
    f=old/'ternary313-controller.json.gz'
    raw=gzip.decompress(f.read_bytes());assert hashlib.sha256(raw).hexdigest()=='2e1f59e57d326035db68907d44bfc081f4f1048dc13ee9c8f768a46eb0f80e9f'
    d=json.loads(raw);U,V,W=[d[k]for k in ('left','right','output')];h=d['child_shift']
    # As in verify_group, but arbitrary denominators rather than powers of two.
    import collections
    B=collections.defaultdict(list)
    for u,v,w,t in zip(U,V,W,h):
        a,b=[[(i,x)for i,x in enumerate(z)if x]for z in [u,v]]
        for g,c in enumerate(w):
            assert c in (-1,0,1)
            if c:B[g,t].append((a,b))
    N=[[[Q(0)]*63 for _ in range(63)]for _ in range(3)];K=[Q(0)]*2
    for (g,t),v in B.items():
        for k in (0,1):
            # Efficient small groups: reconstruct the rational Gram with the
            # generic exact stationary certificate machinery, which also handles non-dyadic weights.
            from signed import gram,make,check
            R=[]
            for a,b in v:
                F,G=(a,b)if k==0 else (b,a)
                row=[0]*(49 if k==0 else 63)
                for i,x in F:row[i]=x
                R.append((row,Q(len(G),len(F))))
            H,da,den=gram(R,len(R[0][0]));r=make(H);check(H,r)
            assert all(not a or b for a,b in zip(da,r['diag']))
            N[k][g][t]=Q(sum(r['diag']),den)
            K[k]=max(K[k],max(Q(a,b)for a,b in zip(da,r['diag'])if b))
        N[2][g][t]=sum(len(a)*len(b)for a,b in v)
    def sub(a,b):return ((a//7-b//7)%9)*7+(a%7-b%7)%7
    col=[[sum(X[sub(dg,t)][t]for t in range(63))for dg in range(63)]for X in N]
    caps=list(map(max,col))
    def add(a,b):return ((a//7+b//7)%9)*7+(a%7+b%7)%7
    fplus=[[add(a,b)for b in range(63)]for a in range(63)]
    fminus=[[sub(a,b)for b in range(63)]for a in range(63)]
    def envelope(Q0):
        # Local upper weights transported by coordinate translation. Convert
        # whole matrices to scaled integers before enumerating all triples.
        den=math.lcm(*(x.denominator for r in Q0 for x in r))
        G=[[0]*63 for _ in range(63)]
        for s in range(63):
            for h,z in enumerate(Q0[s]):
                if z:G[s][fplus[s][h]]=int(den*z)
        cols=[[(i,x)for i,x in enumerate(v)if x]for v in zip(*G)]
        def step(v,g):
            a=[v[fminus[k][g]]for k in range(63)]
            b=[sum(a[k]*y for k,y in l)for l in cols]
            return [b[k]for k in fplus[g]]
        e=step([1]*63,0);two=[step(e,g)for g in range(63)]
        pair=max(max(p)for p in two)
        a,b=0,1;winner=None
        for g in range(63):
            for h in range(63):
                S=two[fminus[h][g]]
                t=step(two[g],h)
                for i,x in enumerate(t):
                    y=S[fplus[i][g]]
                    if x*b>a*y:a,b=x,y;winner=[0,g,h,i]
        return {'lambda':Qlist(Q(a,b*den)), 'word_and_endpoint':winner,
                'max_two_letter_column':Qlist(Q(pair,den*den))}
    en=[envelope(X)for X in N]
    assert en[2]['lambda']==[253432147,400726]
    rawbeta=Q(*en[0]['lambda'])*Q(*en[1]['lambda'])
    assert caps[2]==639
    return {'K_squared':list(map(Qlist,K)),'column_vectors':[[Qlist(v)for v in c]for c in col],
            'max_signed_both_squared':Qlist(caps[0]*caps[1]),'max_unsigned':int(caps[2]),'outgoing_cases':len(B),
            'coefficient_upper':math.sqrt(float(caps[0]*caps[1])), 'envelopes':en,
            'signed_envelope_base':math.sqrt(float(rawbeta))}
if __name__=='__main__':
    d=run();f=P/'grouped313.json'
    if '--verify' in sys.argv:assert json.loads(f.read_text())==d
    else:f.write_text(json.dumps(d,indent=2)+'\n')
    print({k:v for k,v in d.items()if k!='column_vectors'})
