#!/usr/bin/env python3
"""Wide ambient Fano validation: complete exact model sets vs baseline."""
from pair49_shrink import *
from random import Random
def run(T,R,A,S,engine,name):
    f=H/f'deep_local_fano_frontier128_anchor_replay_{name}_{engine}.log'
    inp=' '.join(map(str,[z for x in T for z in x]+[len(S)]+S+[z for X in A for z in (len(X),*X)]))+chr(10)
    Z=subprocess.run([str(H/engine),'2',str(R[0]),str(R[1]),str(R[2]),'13',str(len(T)),'1','ambient','filters'],
                     input=inp,encoding='utf-8',capture_output=True,check=True)
    f.write_text(Z.stdout+Z.stderr)
    results=set()
    for l in Z.stdout.splitlines():
      if not l.startswith('NEW '):continue
      X=list(map(int,l.split()[1:]));V=tuple(tuple(X[j:j+3]) for j in range(0,len(X),3))
      assert len(V)==13 and all(all(x) for x in V)
      assert xor_words(rank1(*x,R) for x in V)==xor_words(rank1(*x,R) for x in T)
      assert V not in results;results.add(V)
    assert Z.stdout.splitlines()[-1].startswith('summary ')
    return results,Z.stdout.splitlines()[-1],Z.stderr
if __name__=='__main__':
    rnd=Random(519832)
    for it,p in enumerate((4,5,6,7,7)):
      R=(9+it%2,10-it%2,10)
      labels=([4,5,6,7]+[4,5,6,4,7] if p==4 else list(range(1,p+1))+[1,2,4,1,2][:9-p])+[0,0,0,0]
      assert len(labels)==13
      Q=list(system_cols(x for x in range(1,1<<13) if not xor_words(labels[j] for j in bits(x))).values())
      assert len(Q)==R[2]
      C=[sum(1<<j for j,z in enumerate(Q) if z>>i&1) for i in range(13)]
      assert all(C)
      while True:
        A=[rnd.randrange(1,1<<R[0]) for _ in C];B=[rnd.randrange(1,1<<R[1]) for _ in C]
        if len(system_cols(A))<R[0] or len(system_cols(B))<R[1]:continue
        X=[sum(b<<(R[1]*j) for j in bits(a)) for a,b in zip(A,B)]
        if len(system_cols(X))==13:break
      T=tuple(sorted(zip(A,B,C)));sl=[xor_words(X[j] for j in bits(z)) for z in Q]
      assert len(system_cols(sl))==R[2]
      scale=170 if it==4 else 20
      candidates=[sorted(set(Y)|set(rnd.sample(range(1,1<<k),scale))) for Y,k in zip((A,B,C),R)]
      t=time.monotonic();M,a,s=run(T,R,candidates,sl,'deep_local_fano_frontier128_anchor.run',f'plant{it}p{p}')
      t1=time.monotonic();N,b,w=run(T,R,candidates,sl,'deep_local_fano_frontier128_filter.run',f'plant{it}p{p}')
      assert T in M and M==N
      print(it,p,len(M),a,s.strip(),b,w.strip(),'seconds',round(t1-t,3),round(time.monotonic()-t1,3),flush=True)
    print('ALL WIDE PLANTS REPLAYED',flush=True)
