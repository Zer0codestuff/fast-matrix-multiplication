"""Independent integer sparse verifier for switched full-roundoff transfer bounds."""
from collections import defaultdict
from grouped import *
def verify_group(R):
    N=[]
    for side in range(2):
        scale=2**max((len(r[side]).bit_length()-1 for r in R),default=0)
        G=defaultdict(int);D=defaultdict(int);Da=defaultdict(int)
        for t in R:
            assert scale%len(t[side])==0
            z=scale*len(t[1-side])//len(t[side]);v=t[side]
            for i,a in v:
                D[i]+=z
                Da[i]+=z*len(v)
            for (i,a),(j,b) in itertools.combinations(v,2):G[min(i,j),max(i,j)]+=z*a*b
        E={k:abs(x) for k,x in G.items() if x}
        adj=defaultdict(set)
        for (i,j),x in E.items():D[i]+=x;D[j]+=x;adj[i].add(j)
        tri=[]
        for i,j in E:
            for k in adj[i]&adj[j]:
                if (G[i,j]*G[i,k]*G[j,k])<0:tri.append((min(E[i,j],E[i,k],E[j,k]),i,j,k))
        for _,i,j,k in sorted(tri,reverse=True):
            z=min(E[i,j],E[i,k],E[j,k])
            E[i,j]-=z;E[i,k]-=z;E[j,k]-=z
            D[i]-=z;D[j]-=z;D[k]-=z
        assert all(q>=0 for q in E.values())
        assert all(D[i]>0 for i in Da)
        K2=max((Q(d,D[i])for i,d in Da.items()),default=Q(0));trace=Q(sum(D.values()),scale)
        N.append((trace,K2))
    E=sum(len(a)*len(b)for a,b in R)
    return N,E
def run(depth,mask):
    B,A=base()
    assert brent(B,(2,2,2))==brent(A,(2,2,2))==64
    symmetry(mask);O=shape()
    old=json.loads((P/f'grouped{depth}_{mask}.json').read_text())
    K=[Q(0),Q(0)];caps=[Q(0)]*3
    for g,d in zip(old['results'],itertools.product(range(2),repeat=depth),strict=True):
        assert tuple(g['digits'])==d
        R=[v for s in (0,1)for v in pathgroups(d,mask,O,s)]
        out=[]
        for X,rec in zip(R,g['matrices'],strict=True):
            val,E=verify_group(X);a,b,c,h,e=rec
            assert E==e and val[0][0]==Q(a,b) and val[1][0]==Q(c,h)
            K=[max(q,k)for q,(_,k) in zip(K,val)]
            out.append((val[0][0],val[1][0],Q(E)))
        norm=[max(out[0][k]+out[2][k],out[1][k]+out[3][k])for k in range(3)]
        assert list(map(Qlist,norm))==g['max_column']
        caps=[max(x,y)for x,y in zip(caps,norm)]
    assert list(map(Qlist,caps))==old['metrics']['max']
    assert caps[2]==8**depth
    assert caps[0]*caps[1]<Q(8)**(2*depth)
    return {'depth':depth,'mask':mask,'left_right_K_squares':list(map(Qlist,K)),
            'left_right_trace_caps':list(map(Qlist,caps[:2])),'standard_trace_cap':Qlist(caps[2]),
            'cases':(2**depth)*4,
            'signed_gram_bound_on_original_levels':float(caps[0]*caps[1])**(0.5/depth)}
if __name__=='__main__':
    depth,mask=map(int,sys.argv[1:3])
    d=run(depth,mask);f=P/f'verified{depth}_{mask}.json'
    if '--save' in sys.argv:f.write_text(json.dumps(d,indent=2)+'\n')
    else:assert json.loads(f.read_text())==d
    print(d)
