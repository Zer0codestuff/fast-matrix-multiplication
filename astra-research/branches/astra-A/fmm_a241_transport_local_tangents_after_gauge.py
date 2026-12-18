"""Transport exact local tangent directions through the four-even global gauge and test exact bounded moves."""
from fmm_a226_global_bases_small_coeffs import *
from itertools import combinations

def main():
 p=__import__('argparse').ArgumentParser();p.add_argument('source',type=Path);p.add_argument('target',type=Path);p.add_argument('change',type=Path);p.add_argument('tangents',type=Path);p.add_argument('out',type=Path);p.add_argument('--alternate',type=Path);a=p.parse_args();n,A=data0(a.source);nn,T=data0(a.target);assert nn==n
 Z=json.loads(a.change.read_bytes());P=json.loads(a.tangents.read_bytes())['raw_tangents'];
 for move in Z['path']:A=apply(A,move)
 assert all(np.array_equal(w,t) for w,t in zip(A,T));F=[w[275:].copy() for w in A];E=[w[:275].copy() for w in A];q=38;D=[n[i]*n[(i+1)%3] for i in range(3)];offs=[0,q*D[0],q*(D[0]+D[1])];M=[]
 key=[]
 for R in P:
    V=[np.zeros(q*d,dtype=np.int16) for d in D]
    for i,x in R['direction']:
        k=max(j for j in range(3) if offs[j]<=i);V[k][i-offs[k]]=x
    W=[v.reshape((q,n[j],n[(j+1)%3])) for j,v in enumerate(V)]
    for move in Z['path']:W=apply(W,move)
    W=[v.ravel().astype(np.int32) for v in W];V0=np.concatenate(W);M.append(V0);key.append(R)
 f0=[w.reshape(q,-1).astype(np.int64) for w in F];Y=ev(f0);b=np.concatenate([w.ravel() for w in f0]);o=np.where(abs(b)>1)[0];assert len(o)==4
 if a.alternate:
    _,Ua=data0(a.alternate)
    for X in Z['path']:Ua=apply(Ua,X)
    assert all(np.array_equal(w[:275],v[:275]) for w,v in zip(A,Ua))
    M.append(np.concatenate([(v[275:]-w[275:]).ravel().astype(np.int32) for w,v in zip(A,Ua)]))
 stats=dict(directions=len(M),directions_meeting_dirty=sum(bool(np.any(w[o])) for w in M),tested_affine_feasible=0,exact_multiple_directions=0,maximum_attempted_blending_degree=2)
 win=None;best=(2,4,int(np.count_nonzero(b)));allmiss=0
 def maybe(v,B):
    nonlocal win,best,allmiss
    if np.any(v&1):return
    U=b+v//2;m=int(np.max(np.abs(U)));k=int(np.count_nonzero(np.abs(U)>1));q0=int(np.count_nonzero(U));s=(m,k,q0)
    if s>=best:return
    stats['tested_affine_feasible']+=1
    U=[U[i:i+38*w].reshape(38,w) for i,w in zip(offs,D)];
    if not np.array_equal(ev(U),Y):allmiss+=1;return
    best=s;win=(U,B);stats['exact_multiple_directions']+=1;print('best',best,B,flush=True)
 for i,v in enumerate(M):
    for t in (1,-1,2,-2,3,-3,4,-4):maybe(t*v,[(i,t)])
 for i,j in combinations(range(len(M)),2):
    if not np.any(M[i][o]) and not np.any(M[j][o]):continue
    for s,t in product((1,-1,2,-2),repeat=2):maybe(s*M[i]+t*M[j],[(i,s),(j,t)])
 if win:
    V,B=win;f=a.out.with_name(a.out.stem+'-EXACT.json');L=[np.concatenate((w.reshape(275,-1),v),axis=0).tolist() for w,v in zip(E,V)]
    with f.open('x') as q:json.dump(dict(n=n,m=313,**dict(zip(('u','v','w'),L))),q,separators=(',',':'));q.write('\n')
    win=dict(path=str(f),combination=[(i,t) for i,t in B],denominator=2)
 with a.out.open('x') as q:json.dump(dict(source=str(a.source),target=str(a.target),tangents=str(a.tangents),dirty_positions=o.tolist(),tests=stats,nearest_nonlinear_misses=allmiss,best=best,exact_improvement=win),q,indent=2);q.write('\n')
 print(stats,best,win,flush=True)
if __name__=='__main__':main()
