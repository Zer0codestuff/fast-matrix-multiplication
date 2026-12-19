"""Finite stronger signed Gram search, with exact weighted triangle slacks."""
from signed import *
def split(a,b,c):
    # Edge magnitudes ab=a, ac=b, bc=c. Upward integer diagonal rounding is PSD-safe.
    return ((a*b+c-1)//c,(a*c+b-1)//b,(b*c+a-1)//a)
def one(G,prior=None):
    n=len(G);E={(i,j):abs(G[i][j]) for i in range(n) for j in range(i+1,n) if G[i][j]}
    base=[G[i][i]+sum(abs(x) for j,x in enumerate(G[i]) if j!=i) for i in range(n)]
    def test(av):
        m=min(av)
        if m==0:return 0,(0,)*3
        opts={(m,m,m),av}
        # Only exact integer edge choices; several clamps avoid wasting uneven edges.
        for p,q in ((5,4),(3,2),(2,1),(3,1)):
            opts.add(tuple(min(w,(p*m)//q) for w in av))
        return max((2*sum(w)-sum(split(*w)),w) for w in opts)
    todo=[]
    for i,j,k in itertools.combinations(range(n),3):
        if G[i][j]*G[i][k]*G[j][k]<0:
            kk=[(i,j),(i,k),(j,k)]
            saving,_=test(tuple(E[e] for e in kk));todo.append((saving,i,j,k))
    todo.sort(reverse=True)
    records=prior['weighted_triangles'] if prior is not None else []
    # The greedy pass shares resources, so each move uses the remaining edge capacities.
    if prior is None:
        records=[]
        for _,i,j,k in todo:
            kk=[(i,j),(i,k),(j,k)];value,used=test(tuple(E[e] for e in kk))
            if value<=0:continue
            records.append([i,j,k,*used])
            for e,w in zip(kk,used):E[e]-=w
        E={(i,j):abs(G[i][j]) for i in range(n) for j in range(i+1,n) if G[i][j]}
    for i,j,k,a,b,c in records:
        assert 0<=i<j<k<n and G[i][j]*G[i][k]*G[j][k]<0
        for e,w in zip(((i,j),(i,k),(j,k)),(a,b,c)):
            assert type(w)==int and 0<w<=E[e]
            E[e]-=w
        for h,x,y in zip((i,j,k),(a+b,a+c,b+c),split(a,b,c)):base[h]+=y-x
    assert min(base)>=0
    return {'diag':base,'weighted_triangles':records}
def main():
    T,n=native();res=[];U,V,W=T;brent(T,n)
    f=P/'stronger313.json.gz';saved=json.loads(gzip.decompress(f.read_bytes())) if '--verify' in sys.argv else None
    ordinary=json.loads(gzip.decompress((P/'signed313.json.gz').read_bytes()))
    for k in range(63):
        both=[]
        for c,F in enumerate((U,V)):
            Z=[]
            for a,b,w in zip(U,V,W):
                if not w[k]:continue
                q=Q(sum(map(abs,b)),sum(map(abs,a)));Z.append((a,abs(w[k])*q) if not c else (b,abs(w[k])/q))
            G,Da,d=gram(Z,len(F[0]))
            if saved:
                p=saved['outputs'][k][c];rec=p['witness']
                if rec['kind']=='uniform':check(G,rec['data']);y=rec['data']
                else:y=one(G,rec['data'])
            else:
                y=one(G);q0=ordinary['outputs'][k]['left' if c==0 else 'right']
                if sum(y['diag'])>=sum(q0['diag']):
                    y=q0;rec={'kind':'uniform','data':y}
                else:rec={'kind':'weighted','data':y}
            g=Q(sum(y['diag']),d);q=max(Q(a,b) for a,b in zip(Da,y['diag']) if b)
            both.append({'trace':Qlist(g),'abs_ratio_sq':Qlist(q),'witness':rec})
        res.append(both)
    peak=max(Q(*r[0]['trace'])*Q(*r[1]['trace'])for r in res)
    ds={'outputs':res,'beta_square':Qlist(peak),
        'uniform_left_K_square':Qlist(max(Q(*r[0]['abs_ratio_sq'])for r in res)),
        'uniform_right_K_square':Qlist(max(Q(*r[1]['abs_ratio_sq'])for r in res))}
    if saved is not None:assert saved==ds
    else:f.write_bytes(gzip.compress(json.dumps(ds,separators=(',',':')).encode(),mtime=0))
    print(ds['beta_square'],math.sqrt(float(peak)),ds['uniform_left_K_square'],ds['uniform_right_K_square'],
        sum(q['witness']['kind']=='weighted'for r in res for q in r))
if __name__=='__main__':main()
