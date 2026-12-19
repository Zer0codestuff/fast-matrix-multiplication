#!/usr/bin/env python3
"""Positive hunt in quotient-rank three via rank4 transverse decompositions."""
from pair49_shrink import *
from math import comb
def gen(S,m,H0,args):
    A,B,C=[[t[(m+r)%3] for t in S] for r in (1,2,0)]
    D0=[sum(b<<(16*i) for i in bits(a)) for a,b in zip(A,B)]
    P0={a:b for a,b in zip(A,B)};P1={b:a for a,b in zip(A,B)}
    W={}
    for i,x in enumerate(D0):
        z=1<<i
        while x:
            k=x.bit_length()-1
            if k not in W:W[k]=(x,z);break
            y,u=W[k];x^=y;z^=u
        assert x
    pivots=sorted(W,reverse=True)
    def mat(a,b):return sum(b<<(16*i) for i in bits(a))
    @lru_cache(maxsize=180000)
    def quo(a,b):
        x=mat(a,b);z=0
        for k in pivots:
            if x>>k&1:u,v=W[k];x^=u;z^=v
        return x,z
    def rank1(x):
        V=[(x>>(16*j))&65535 for j in range(16)];S=set(V)-{0}
        if len(S)!=1:return None
        return sum(1<<j for j,v in enumerate(V) if v),next(iter(S))
    def axes(x):
        V=[(x>>(16*j))&65535 for j in range(16)]
        Y=[sum(((v>>j)&1)<<i for i,v in enumerate(V)) for j in range(16)]
        return list(system_cols(Y).values()), list(system_cols(V).values())
    G={}
    for u,r in H0['masks']:
      if r==2:
        x=xor_words(D0[i] for i in bits(u));aa,bb=axes(x)
        assert len(aa)==len(bb)==2
        for a,b in product((*aa,aa[0]^aa[1]),(*bb,bb[0]^bb[1])):
            if rank1(x^mat(a,b)) is None:continue
            q,k=quo(a,b)
            if q:G.setdefault(q,set()).add((a,b,k))
    def buckets(q,k,a,b):
        V=set(G.get(q,[(a,b,k)]))
        for x,y,z in list(V):
            for u,v in [(x,y^P0.get(x,0)),(x^P1.get(y,0),y)]:
                if u and v:
                    s,w=quo(u,v);assert s==q,(m,q,k,a,b,x,y,z,u,v,s,w,quo(x,y),P0.get(x),P1.get(y))
                    V.add((u,v,w))
        return sorted(V)
    def psbits(X):
        return sorted(set(xor_words(X[j] for j in bits(z)) for z in range(1<<len(X))))
    def make4(u):
        x=xor_words(D0[i] for i in bits(u));AA,_=axes(x);assert len(AA)==4
        cc={xor_words(a for j,a in enumerate(AA) if i>>j&1):i for i in range(16)}
        V=[(x>>(16*j))&65535 for j in range(16)]
        Y=[sum((v>>j&1)<<i for i,v in enumerate(V)) for j in range(16)]
        BB=[sum((cc[y]>>k&1)<<j for j,y in enumerate(Y)) for k in range(4)]
        return x,AA,BB
    def make_choice(x,AA,BB,desc):
        pp,co=desc
        aa=[xor_words(a for j,a in enumerate(AA) if i>>j&1) for i in pp]
        bb=[xor_words(BB[j] for j in range(4) if co[1<<j]>>k&1) for k in range(4)]
        U=[(*quo(a,b),a,b) for a,b in zip(aa,bb)]
        assert xor_words(mat(a,b) for _,_,a,b in U)==x
        if all(v for v,k,a,b in U) and len({v for v,k,a,b in U})==4 and len(system_cols(w[0] for w in U))==3:return U
    cc0=[]
    rt=lambda U:len(system_cols(U))
    for pp in combinations(range(1,16),4):
        if rt(pp)!=4:continue
        co={xor_words(a for j,a in enumerate(pp) if i>>j&1):i for i in range(16)}
        cc0.append((pp,co))
    assert len(cc0)==840
    rng=Random(args.seed);ct=Counter();out=[];seen=set()
    R4=[u for u,r in H0['masks'] if r==4 and args.min_anchor_support<=u.bit_count()<=args.max_anchor_support]
    anchors=[];seek={}
    for w in rng.sample(R4,min(len(R4),args.tries)):
      rec=make4(w);ct['anchors']+=1
      for desc in rng.sample(cc0,args.choices):
        U=make_choice(*rec,desc)
        if U is None:continue
        ct['quotient_anchors']+=1
        Q=list(system_cols(q for q,k,a,b in U).values());assert len(Q)==3
        def Qmask(u):return xor_words(Q[j] for j in bits(u))
        Qmap={Qmask(i):i for i in range(8)}
        V={q:(k,a,b) for q,k,a,b in U}
        heav=sum(q in G for q in Qmap if q)
        if args.use_heavy and not heav:
            ct['zero_heavy_rejected']+=1;continue
        for (q,k,a,b),(r,l,x,y) in combinations(U,2):
            z=q^r
            if z not in V and z not in G:seek.setdefault(z,mat(a,b)^mat(x,y))
        anchors.append((w,U,Qmap,V))
    keys=sorted(seek);exact_missing=defaultdict(list)
    decode=lambda x:' '.join(str((x>>(64*i))&((1<<64)-1)) for i in range(4))
    Ms=[xor_words(D0[i] for i in bits(u)) for u,r in H0['masks'] if r<=3]
    inp=f'{len(Ms)} {len(keys)}'+chr(10)+chr(10).join(map(decode,Ms+[seek[z] for z in keys]))+chr(10)
    Z=subprocess.run([str(H/'pair49_missing_rank1.run')],input=inp,encoding='utf-8',capture_output=True,check=True)
    ct['complete_missing_cosets_checked']=len(keys)
    L=Z.stdout.splitlines();assert L[-1].startswith('summary ')
    for l in L[:-1]:
        k,a,b=map(int,l.split());q,u=quo(a,b);assert q==keys[k]
        exact_missing[q].append((a,b,u));ct['verified_rank1_in_missing']+=1
    plane_cache={}
    for w,U,Qmap,V in anchors:
      key=tuple(sorted(Qmap))
      B0={q:buckets(q,*V[q]) if q in V else (buckets(q,*[x for x in (next(iter(G[q]))[2],*next(iter(G[q]))[:2])]) if q in G else exact_missing[q]) for q in Qmap if q}
      if key in plane_cache:
          cutoff=plane_cache[key]
      else:
          allY=[(q,a,b,k) for q,L in B0.items() for a,b,k in L]
          r0=system_cols(sum(((Qmap[t[0]]>>j)&1)<<i for i,t in enumerate(allY)) for j in range(3))
          piv=sorted(r0,reverse=True)
          def rowred(u):
              for h in piv:
                  if u>>h&1:u^=r0[h]
              return u
          labels={rowred(sum(((t[3]>>i)&1)<<j for j,t in enumerate(allY))) for i in range(49)}-{0}
          cutoff=min(len(allY)+1,len(labels))
          plane_cache[key]=cutoff
      if args.use_heavy:
          occupied=sum(bool(g) for g in B0.values())
          heav=sum(q in G for q in Qmap if q)
          lowest={1:7,2:6}.get(heav,4)
          if occupied<lowest:
              ct['heavy_occupancy_cutoff']+=1;continue
      if cutoff<7:ct['whole_plane_cutoff']+=1;continue
      ct['anchors_after_cutoff']+=1
      if args.cutoff_only:continue
      pu=0
      for g in B0.values():
          if not g:continue
          u0=g[0][2]
          for a,b,u in g:pu|=u^u0
      C0=[]
      for q,g in B0.items():
          if not g:continue
          C0.append((q,g[0][2]))
      J0={q:u for q,u in C0}
      for L in combinations(C0,3):
          if xor_words(q for q,u in L)==0:pu|=xor_words(u for q,u in L)
      W0=pu^0
      # The four anchors are fixed in the positive hunt. Its transverse
      # rank4 sum is one of the quotient relations.
      W0|=w
      # Other generic relations are accounted for by all nonempty subsets.
      for j in range(1,1<<len(C0)):
          if xor_words(C0[k][0] for k in bits(j))==0:W0|=xor_words(C0[k][1] for k in bits(j))
      if W0.bit_count()-rt(C[i] for i in bits(W0))<4:continue
      stamp=tuple(sorted(Qmap)),tuple(sorted(U))
      if stamp in seen:continue
      seen.add(stamp);ct['support_admissible']+=1
      L0=[];Q0=[]
      for q,g in B0.items():
          if q in V:k,a,b=V[q];L0.append((q,a,b,k))
          for a,b,k in g:
              if q in V and V[q]==(k,a,b):continue
              Q0.append((q,a,b,k))
      if len(L0)+len(Q0)<6:ct['capacity_lt6']+=1;continue
      choices=[]
      for d in range(2,min(len(Q0),args.max_changed-4)+1):
        if len(choices)>args.max_subsets:ct['choices_capped']+=1;break
        L=comb(len(Q0),d)
        if L>args.max_subsets:ct['choices_capped']+=1;choices.extend(tuple(rng.sample(Q0,d)) for _ in range(args.max_subsets))
        else:choices.extend(combinations(Q0,d))
      if len(choices)>args.max_subsets:ct['choices_capped']+=1;choices=rng.sample(choices,args.max_subsets)
      for Y in choices:
          T=L0+list(Y);k=len(T)
          R=[sum(((Qmap[t[0]]>>j)&1)<<i for i,t in enumerate(T)) for j in range(3)]
          # Coordinates outside the span of quotient relations do not change
          # old columns, nor can they be omitted.
          U0={0}
          for h in R:U0|={x^h for x in U0}
          P=[sum(((t[3]>>i)&1)<<j for j,t in enumerate(T)) for i in range(49)]
          I=[i for i,v in enumerate(P) if v not in U0]
          cnt=k+1
          if len(I)<cnt or len(I)-rt(C[i] for i in I)<4:ct['exterior_deficiency_lt4']+=1;continue
          ct['tested_exterior_sets']+=1
          r0=system_cols(R);J=sorted(r0,reverse=True)
          def rowred(u):
              for h in J:
                  if u>>h&1:u^=r0[h]
              return u
          Rows=[rowred(P[i]) for i in I]
          dim=k-3;vals_seen=set();nodes=0
          if len(set(Rows))<cnt or rt(Rows)!=dim:continue
          def decode(start,rows,labels,E):
              nonlocal nodes
              if nodes>=args.max_omits:return
              if len(rows)==dim:
                  x=solve_system(R+rows,[0,0,0]+labels,k)
                  assert x is not None
                  x=tuple(x)
                  if x in vals_seen:return
                  vals_seen.add(x)
                  if not all(x):return
                  ch={i:xor_words(x[j] for j in bits(P[i])) for i in I}
                  O={i for i in ch if ch[i]==C[i]}
                  if len(O)<cnt:return
                  def lift(a0,b0,c0):
                      T=[0]*3
                      for j,v in enumerate((a0,b0,c0)):T[(m+j+1)%3]=v
                      return tuple(T)
                  B1=[lift(a,b,c) for (q,a,b,u),c in zip(T,x)]
                  B1.extend(lift(a,b,c^ch.get(i,0)) for i,(a,b,c) in enumerate(zip(A,B,C)) if c^ch.get(i,0))
                  assert len(B1)==49+k-len(O)<=48
                  z=residual(B1,shape,goal);flag=member(system_cols(jacobian(B1,shape)),z)
                  ct['binary',len(B1)]+=1;ct['mod4']+=flag
                  out.append({'mode':m,'terms_mod2':B1,'compatible_mod4':flag,'omitted':sorted(O)})
                  if flag:print('MOD4 COMPATIBLE',O,flush=True)
                  return
              # Decodable labels in the current span can already be
              # compared; every remaining distinct nonzero row can match
              # at most one target regardless of unchosen variables.
              hits=0;free=set()
              for u,i in zip(Rows,I):
                  v=u;x=0
                  while v:
                      h=v.bit_length()-1
                      if h not in E:break
                      y,z=E[h];v^=y;x^=z
                  if v:free.add(u)
                  elif x==C[i]:hits+=1
              if hits+len(free)<cnt:return
              for jj in range(start,len(I)):
                  nodes+=1
                  if nodes>=args.max_omits:return
                  u=Rows[jj];x=C[I[jj]]
                  while u:
                      h=u.bit_length()-1
                      if h not in E:break
                      y,z=E[h];u^=y;x^=z
                  if not u:continue
                  F0=E.copy();F0[h]=(u,x)
                  decode(jj+1,rows+[P[I[jj]]],labels+[C[I[jj]]],F0)
          decode(0,[],[],{})
          ct['decoder_nodes']+=nodes
          if nodes>=args.max_omits:ct['decoder_capped']+=1
    print(dict(ct),flush=True)
    return {'counts':ct,'candidates':out}
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--index',default=0,type=int);p.add_argument('--mode',default=0,type=int)
    p.add_argument('--min-anchor-support',default=4,type=int);p.add_argument('--max-changed',default=17,type=int)
    p.add_argument("--max-anchor-support",default=49,type=int)
    p.add_argument('--tries',default=500,type=int);p.add_argument('--choices',default=3,type=int)
    p.add_argument('--max-subsets',default=150,type=int);p.add_argument('--max-omits',default=100000,type=int)
    p.add_argument('--seed',default=2554,type=int);p.add_argument('--cutoff-only',action='store_true');p.add_argument('--use-heavy',action='store_true');args=p.parse_args()
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();i=args.index
    S=[tuple(map(int,l.split())) for l in F[50*i+1:50*(i+1)]]
    m=args.mode;A,B=[[t[(m+j)%3] for t in S] for j in (1,2)]
    inp=' '.join(map(str,A+B))+chr(10)
    Z=subprocess.run([str(H/'pair49_rank4.run'),'30000000','49'],input=inp,encoding='utf-8',capture_output=True,check=True)
    hh,ss,*L=Z.stdout.splitlines();assert int(ss.split()[2])<30000000
    masks=[list(map(int,l.split())) for l in L]
    X=gen(S,m,{'masks':masks},args)
    (H/(f'pair49_escape_quota3_completed_buckets_{i}_{m}_{args.seed}.json')).write_text(json.dumps(X,separators=(',',':'))+chr(10))
