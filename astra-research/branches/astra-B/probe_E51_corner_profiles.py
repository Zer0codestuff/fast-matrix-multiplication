"""Look for new matched rank wins using a physically punctured rational leaf."""
from pathlib import Path
from itertools import permutations,product
from functools import cache
import json,time,sys
from B_irregular_winograd_cost import WINOGRAD,STRASSEN,leaf_shapes
HERE=Path(__file__).resolve().parent

def run(N=34):
    start=time.monotonic();ref=json.loads((HERE/'B-E51-COUPLED-AXCH-CLOSURE-cap64-wide-final.json').read_text())
    pick=HERE/f'B-E51-ADAPTIVE-SNAPSHOT-cap{N}-wide.json';pick=pick if pick.exists() and '--lite' not in sys.argv else HERE/f'B-E51-ADAPTIVE-SNAPSHOT-cap{N}.json';leaves=json.loads(pick.read_text());R={tuple(h):q for h,old,q in leaves}
    X=json.loads((HERE/'B-E51-CORNER-SINGLETON-ALL-MASKS.json').read_text());Y={}
    for S in X:
        if max(S['shape'])>N:continue
        path=(HERE/(S['path'].removesuffix('.txt.gz')+'-multi-tail-corners.json'))
        mul=json.loads(path.read_text())['bounds'] if path.exists() else []
        slate=[dict(mask=o['mask'],tail_sets=tuple((a,)for a in o['best_tail']),rank=o['rank']) for o in S['masks'] if o['guaranteed_savings']]+mul
        if '--bond' in sys.argv and max(S['shape'])==31:
            a,b,c=S['shape'];d=b//2;k=2*d-a
            for n in range(1,k):
                slate.append(dict(mask=(2,),tail_sets=(tuple(range(3,3+n)),(b-1,),(c-1,)),rank=S['source_rank']-n*(2*d-k-1),bond_targets=tuple(range(3,4+n))))
        for p in permutations(range(3)):
            # Local role z is old leaf role p[z]. A hole goes to the unique
            # old directed leg connecting those two roles, transposing if needed.
            native=tuple(S['shape'][i]for i in p);perm=tuple(next(q for q in range(3)if {q,(q+1)%3}=={p[i],p[(i+1)%3]})for i in range(3))
            for o in slate:
                m=sum(1<<j for j in range(3) if perm[j] in o['mask'])
                if o['rank']>=S['source_rank']:continue
                sizes_native=tuple(len(o['tail_sets'][p[j]])for j in range(3))
                Y.setdefault(native,[]).append((m,sizes_native,dict(path=S['path'],native_to_original=p,leg_mask=sum(1<<i for i in o['mask']),tail_original=o['tail_sets'],leaf_rank=o['rank'],bond_targets=o.get('bond_targets'))))
    @cache
    def best(native,mask,caps):
        tab=Y.get(native)
        if not tab or not mask:return None
        W=[]
        for q,s,x in tab:
            if q&mask!=q:continue
            u0={v for p in range(3) if q&(1<<p) for v in (p,(p+1)%3)}
            if all(s[i]<=caps[i]for i in u0):W.append(x)
        return min(W,key=lambda z:z['leaf_rank'])if W else None
    counts=[0,0,0];out=[];near=[]
    for _,h,old,q in ref['results']:
        h=tuple(h)
        if h[0]<47 or h[1]<59:continue
        # Every currently registered small punctured witness has two axes 31
        # and a third axis at least 25. With a half split plus offset at most
        # one, these dimension floors exclude no possible supported leaf.
        winner=None
        for H in set(permutations(h)):
            A=tuple((u//2,(u+1)//2)for u in H)
            for sh in product((0,1),repeat=3):
                B=tuple((x-v,y+v)for (x,y),v in zip(A,sh,strict=True))
                if any(min(u)<=0 or max(u)>N for u in B):continue
                for flip in product((0,1),repeat=3):
                    P=tuple((u[f],u[1-f])for u,f in zip(B,flip,strict=True));large=tuple(v[1] for v in B);small=tuple(v[0]for v in B)
                    shape_mask=sum(1<<i for i,(l,s)in enumerate(zip(large,small,strict=True))if l!=s)
                    if shape_mask in (0,1,2,4):continue
                    high=tuple(0 if x[0]==l else 1 for x,l in zip(P,large,strict=True))
                    for src,rule in [('Winograd',WINOGRAD),('Strassen',STRASSEN)]:
                        L=leaf_shapes(P,rule)
                        if not any(t in Y for t in L):continue
                        r=sum(R[tuple(sorted(t))]for t in L);r0=r;details=[];counts[0]+=1
                        if r<q:continue # inconsistent baseline/leaf policies; not used for a claim
                        for z,(T0,V) in enumerate(zip(L,rule,strict=True)):
                            if T0 not in Y:continue
                            mask=0
                            for p,(i,j) in enumerate(((0,1),(1,2),(0,2))):
                                if T0[i]>small[i] and T0[j]>small[j] and not V[p][2*high[i]+high[j]]:mask|=1<<p
                            C=best(T0,mask,tuple(max(0,x-y)for x,y in zip(T0,small,strict=True)))
                            if C and C['leaf_rank']<R[tuple(sorted(T0))]:
                                counts[1]+=1;d=R[tuple(sorted(T0))]-C['leaf_rank'];r-=d;details.append(dict(product=z+1,leaf_shape=T0,allowed_mask=mask,saving=d,**C))
                        if not details:continue
                        if winner is None or r<winner['rank']:
                            winner=dict(shape=h,ordered_shape=H,native_rank=q,method=src,partition=P,mask=details,plain_rank=r0,rank=r,leaves=L)
        if winner:
            counts[2]+=1
            if winner['rank']<q:out.append(winner);print('new possible gain',winner,flush=True)
            else:near.append(winner)
    doc=dict(cap=N,scope='same matched final cap64 E51 closure; cap34 leaf snapshot same E48/E45/E49 stages, only target shapes with logged matched final rank; 0/1 partition offset and exact Strassen/Winograd orbit patterns, punctured leaves use exact singleton omission on fixed witness; cross-stage claims only once verified',leaf_snapshot=pick.name,counts=counts,improved=sorted(out,key=lambda r:r['rank']-r['native_rank']),nearest=sorted(near,key=lambda r:r['rank']-r['native_rank'])[:25],secs=time.monotonic()-start)
    (HERE/('B-E51-CORNER-ADAPTIVE-PROFILE-WINS' + ('-bond' if '--bond' in sys.argv else '') + '.json')).write_text(json.dumps(doc,indent=2)+'\n');print({k:v if k not in ('improved','nearest')else v[:4]for k,v in doc.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 34)
