"""Exact arithmetic overlay for entirely irregular 2×2×2 outer decompositions."""
from pathlib import Path
from dataclasses import replace
from itertools import product, permutations
from collections import Counter
import sys,json,time,gzip
from compare_E35_arithmetic_closure import A,auditable,multiply
from compare_B_odd_arithmetic_matched import offered,e51_seeds
from compare_B_E51_coupled_arithmetic import witness_seeds
from B_irregular_winograd_cost import cost,leaf_shapes
HERE=Path(__file__).resolve().parent

def codebook():
    C={}
    for order in product(range(2),repeat=3):
        part=tuple((2,1) if i==0 else (1,2) for i in order)
        w=cost(part,'winograd-pane');z=cost(part,'winograd-direct');sp=cost(part,'strassen')
        assert w['local_leaves']==z['local_leaves']
        terms=tuple((p,u-1,v-1,z0[-1],w0[-1])for (p,u,v,*_),w0,z0 in zip(w['panel_colors'],w['panel_colors'],z['panel_colors'],strict=True))
        ct=tuple((p,u-1,v-1,n)for p,u,v,a,b,n in sp['panel_colors'])
        C[order]=list(Counter(tuple(x-1 for x in l)for l in w['local_leaves']).items()),terms,list(Counter(tuple(x-1 for x in l)for l in sp['local_leaves']).items()),ct
    return C

def geometry(T):
    for A0 in T:
        for p in set(permutations(A0)):
            sizes=tuple((n//2,n-n//2)for n in p)
            for u in product((0,1),repeat=3):
                # even split (modulo parity) or shift a single unit
                S=tuple((a-r,b+r) for (a,b),r in zip(sizes,u,strict=True))
                if all(a==b for a,b in S):continue
                yield A0,p,S

def scan(cap,blocks):
    tick=time.monotonic();base=[replace(s,augmented=0)for s in A.seeds(cap,True)+auditable(cap,False)+auditable(cap,True)+offered(cap)+e51_seeds(cap)+witness_seeds(cap)]
    raw=base+multiply(base,cap);common={u.tag:u for u in raw+list(A.inflate(raw,cap,True))}
    T=[(a,b,c)for c in range(24,cap+1)for b in range(24,c+1)for a in range(24,b+1)if 5*c<=6*a and (a%2+b%2+c%2)>=2]
    book=codebook();Q=set();geom=list(geometry(T))
    for _,p,S in geom:
        # Without constructing a big closure tree for each permutation/order,
        # covering all eight local rectangles per outer shape is cheap enough.
        for a,b,c in product(*S):Q.add(tuple(sorted((a,b,c))))
    rows=[]
    for n in range(10,cap//2+1):
        for u in range(max(2,n-6),min(cap,n+10)+1):
            for v in range(max(2,u-5),u+1):
                if u+v<=cap:rows.append((u,v,n));Q.update((tuple(sorted((u,n,n))),tuple(sorted((v,n,n)))))
    Q=sorted(Q);ln=max(max(q)for q in Q)
    J=dict(cap=cap,tested_targets=len(T),outer_geometries=len(geom),leaf_shapes=len(Q),scope='Matched scalar arithmetic, previous row-only shared irregular recipes and legacy seeds both available; arbitrary 2-block outer dimensions compare the better of Strassen and direct Winograd to that same library plus shared Winograd. All leaf shapes are priced from one fixed table. Same leaf DP and identical views; fixed-depth arithmetic overlay then standard closure. Counts not timings.',blocks={})
    for B in blocks:
        P0=A.run(ln,B,{k:v for k,v in common.items()if max(v.shape)<=ln},Q)
        V={tuple(x['shape']):x for x in P0['details']};assert V.keys()==set(Q)
        R={h:(x['rank'],x['linear']+h[0]*h[2])for h,x in V.items()};best0={};best1={}
        for h,p,S in geom:
            A0=(S[0][0],S[0][1]-S[0][0]);A1=(S[1][0],S[1][1]-S[1][0]);A2=(S[2][0],S[2][1]-S[2][0]);A01=(A0,A1,A2)
            cells=[[U[a]*W[b]for a,b in product((0,1),repeat=2)]for U,W in ((A0,A1),(A1,A2),(A0,A2))]
            for u,(mask,terms,smask,sterms) in book.items():
                m=0;s=0
                for loc,k in mask:
                    a,b,c=out=tuple(S[i][j]for i,j in enumerate(loc));t,r=R[tuple(sorted(out))]
                    m+=k*t;s+=k*(r-a*c)
                s+=p[0]*p[2];W0=W1=0
                for phase,i,j,l0,l1 in terms:
                    t=cells[phase][i*2+j];W0+=l0*t;W1+=l1*t
                x=(2*B-1)*m+s
                d0=x+W0;d1=x+W1
                if h not in best0 or d0<best0[h][0]:best0[h]=(d0,m,s+W0,p,S,u,mask,W0,'winograd-direct')
                if h not in best1 or d1<best1[h][0]:best1[h]=(d1,m,s+W1,p,S,u,mask,W1,'winograd-pane')
                m=0;s=0
                for loc,k in smask:
                    a,b,c=out=tuple(S[i][j]for i,j in enumerate(loc));t,r=R[tuple(sorted(out))]
                    m+=k*t;s+=k*(r-a*c)
                s+=p[0]*p[2];W2=sum(cells[phase][u0*2+v0]*w for phase,u0,v0,w in sterms)
                d2=(2*B-1)*m+s+W2
                if d2<best0[h][0]:best0[h]=(d2,m,s+W2,p,S,u,smask,W2,'strassen')
        pool=dict(common);cases={}
        for u,v,n in rows:
            h=(u+v,2*n,2*n);k=(4*n*n+(4*u+7*v)*n);r0,s0=R[tuple(sorted((u,n,n)))];r1,s1=R[tuple(sorted((v,n,n)))]
            r=4*r0+3*r1;S=4*(s0-u*n)+3*(s1-v*n)+k+h[0]*h[2];t=f'row-history-{u}-{v}-{n}'
            pool[t]=A.Seed(tuple(sorted(h)),r,S,0,t,'prior row-only shared Winograd',h,None)
        for tag,VV,aug in [('direct',best0,0),('shared',best1,1)]:
            for h,(score,r,s,physical,pa,sw,mask,w,formula) in VV.items():
                t=f'allaxis-{tag}-'+'.'.join(map(str,h))
                pool[t]=A.Seed(h,r,s,aug,t,'B_irregular_winograd_cost.py',physical,None)
                CC=Counter()
                for loc,cnt in mask:CC[tuple(pa[i][j]for i,j in enumerate(loc))]+=cnt
                leaves=sorted(CC.items())
                cases[t]=dict(sorted_shape=h,native_shape=physical,ordered_partitions=tuple(tuple(A0[i]for i in ((1,0)if not sw[k] else (0,1)))for k,A0 in enumerate(pa)),pattern=sw,mode=tag,formula=formula,multiplications=r,normalized=s,linear=s-physical[0]*physical[2],outer_linear=w,children=leaves)
        q=[(51,62,62),(52,61,63),(53,61,63),(37,43,45),(cap-3,cap-1,cap-1)];q=[k for k in q if max(k)<=cap]
        out=A.run(cap,B,pool,q);tops=[tuple(x['shape'])for x in out['top'][:10]if tuple(x['shape'])not in q]
        if tops:out=A.run(cap,B,pool,q+tops)
        used=set()
        def visit(t):
            if t['op']=='SPLIT':visit(t['first']);visit(t['second'])
            elif t['op']=='SEED' and t['tag']in cases:used.add(t['tag'])
        for q in out['details']:visit(q['witness'])
        for t in used:
            u0=cases[t];V0=cost(u0['ordered_partitions'],u0['formula'])
            assert V0['outer_linear']==u0['outer_linear'],(u0,V0)
            assert Counter(V0['local_leaves'])==dict(u0['children']),(u0,V0)
        linked={tuple(sorted(s))for tag in used for s,j in cases[tag]['children']}
        J['blocks'][B]=dict(result=out,used_outer={t:cases[t]for t in sorted(used)},replayed_inner=[V[q]for q in sorted(linked)],stage_native=sum(x[0]<best0[h][0]for h,x in best1.items()))
        print(B,J['blocks'][B]['stage_native'],out['improved'],out['total_normalized_saving'],out['top'][:3],flush=True)
    J['elapsed']=time.monotonic()-tick
    (HERE/f'B-E51-WINOGRAD-ALL-AXES-WIDE-MATCHED-cap{cap}-b{"-".join(map(str,blocks))}.json.gz').write_bytes(gzip.compress(json.dumps(J,separators=(',',':')).encode(),mtime=0))
if __name__=='__main__':scan(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
