#!/usr/bin/env python3
"""Certify additional intrinsic tensor isomorphisms via colored slice spaces."""
from pair49_n13_tensor_invariants import *
from itertools import permutations

def matrix_transpose(t,a,b):
    return sum(((t>>(b*i+j))&1)<<(a*j+i) for i in range(a) for j in range(b))

def simultaneous(F,G,a,b,cap=30000):
    """Solve A F_i = G_i C simultaneously; require A and C invertible."""
    rows=[];bm=(1<<b)-1;na=a*a
    for M,N in zip(F,G):
        col=[sum(((M>>(b*k+j))&1)<<k for k in range(a)) for j in range(b)]
        row=[(N>>(b*i))&bm for i in range(a)]
        for i,j in product(range(a),range(b)):
            z=(col[j]<<(a*i))^sum(1<<(na+b*k+j) for k in bits(row[i]))
            if z:rows.append(z)
    S=system_cols(rows);piv=sorted(S);free=[j for j in range(na+b*b) if j not in S]
    B=[]
    for f in free:
        v=1<<f
        for p in piv:
            if (v&S[p]).bit_count()%2:v|=1<<p
        assert all(not ((z&v).bit_count()%2) for z in S.values());B.append(v)
    def check(v):
        A=[(v>>(a*j))&((1<<a)-1) for j in range(a)]
        if len(system_cols(A))<a:return
        C=[(v>>(na+b*j))&bm for j in range(b)]
        if len(system_cols(C))<b:return
        for M,N in zip(F,G):
            for i,z in enumerate(A):
                L=xor_words((M>>(b*j))&bm for j in bits(z))
                V=xor_words(C[j] for j in bits((N>>(b*i))&bm))
                assert L==V
        return {'left':A,'right_inverse':C,'nullity':len(B)}
    n=1<<len(B);count=min(n,cap);exact=n<=cap
    if exact:
        for i in range(1,n):
            x=check(xor_words(B[j] for j in bits(i)))
            if x is not None:return x,True
    else:
        rng=Random(7043+len(B))
        for t in range(count):
            u=rng.randrange(1,n);x=check(xor_words(B[j] for j in bits(u)))
            if x is not None:return x,True
    return None,exact

def certify(F,G,args):
    dim=F['rank_type'];dim1=G['rank_type']
    Q=[raw(F,m) for m in range(3)];R=[raw(G,m) for m in range(3)]
    C=[colors(x,max(x)+1) for _,x in Q]
    D=[colors(x,max(x)+1) for _,x in R]
    s=[Counter(x) for x in C];t=[Counter(x) for x in D]
    m=max(range(3),key=lambda j:(len(s[j]),-dim[j]))
    α,β=(m+1)%3,(m+2)%3;d=dim[m];a,b=dim[α],dim[β]
    a0=[(1,)*0]
    source=C[m];Fr=Q[m][0]
    # Choose a source covector basis with the rarest colors first.
    B=[];used={0}
    for x in sorted(range(1,1<<d),key=lambda x:(s[m][source[x]],x)):
        if x in used:continue
        B.append(x);used|={x^y for y in used}
        if len(B)==d:break
    assert len(used)==(1<<d)
    # List the source space in coordinates of B, as needed by partial embeddings.
    J=[0]
    for x in B:J+= [x^u for u in J]
    taken=0;complete=0;unknown=False
    for p in permutations(range(3)):
      if any(dim[i]!=dim1[p[i]] or s[i]!=t[p[i]] for i in range(3)):continue
      n=p[m];S=D[n];V=defaultdict(list)
      for u,x in enumerate(S):V[x].append(u)
      Gr=R[n][0]
      if p[α]!=(n+1)%3:
        assert p[β]==(n+1)%3
        Gr=[matrix_transpose(v,b,a) for v in Gr]
      def rec(K,L):
        nonlocal taken,complete,unknown
        if taken>=args.nodes:unknown=True;return
        j=len(K)
        if j==d:
            complete+=1
            q,cert=simultaneous([Fr[x] for x in B],[Gr[x] for x in K],a,b,args.linear_cap)
            if not cert:unknown=True
            if q:
                return {'modes':p,'slice_mode':m,'source_basis':B,'target_basis':K,'matrix_isotopy':q}
            return
        k=len(L);v0=source[B[j]];L0=set(L)
        want=[source[J[i+k]] for i in range(k)]
        for x in V[v0]:
            if x in L0:continue
            taken+=1
            if taken>=args.nodes:unknown=True;return
            W=[x^u for u in L]
            if any(S[u]!=c for u,c in zip(W,want)):continue
            q=rec(K+[x],L+W)
            if q:return q
        return
      res=rec([], [0])
      if res:return res,taken,complete,False
    return None,taken,complete,unknown

def main(args):
    F=json.loads((H/'pair49_deep_removals_classified_n13_unpeeled.json').read_text())
    J=json.loads((H/'pair49_n13_tensor_invariant_clusters.json').read_text())
    Q=H/f'pair49_n13_tensor_isomorphisms{args.tag}.jsonl';done=set()
    if Q.exists():
        for l in Q.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            done.add((u['source'],u['target']))
    T=Counter();timer=time.monotonic()
    for Z in J:
      if len(Z)<2:continue
      for a,b in combinations(Z,2):
        if (a,b) in done:continue
        v,n,c,unknown=certify(F[a],F[b],args)
        u={'source':a,'target':b,'certificate':v,'nodes':n,'complete':c,'unknown':unknown,'weight_a':len(F[a]['masks']),'weight_b':len(F[b]['masks'])}
        with Q.open('a') as f:print(json.dumps(u,separators=(',',':')),file=f,flush=True)
        T['yes' if v else 'unknown' if unknown else 'no']+=1
        print(a,b,bool(v),n,c,unknown,dict(T),round(time.monotonic()-timer,2),flush=True)
        if args.limit and sum(T.values())>=args.limit:return
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--nodes',type=int,default=30000);a.add_argument('--linear-cap',type=int,default=30000)
    a.add_argument('--tag',default='');a.add_argument('--limit',type=int,default=0);main(a.parse_args())
