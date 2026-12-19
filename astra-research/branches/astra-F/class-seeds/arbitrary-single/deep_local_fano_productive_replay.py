#!/usr/bin/env python3
"""Independent planted full-model comparison and measured C5 samples."""
from pair49_shrink import *
import random,sys
def run(T,R,m,E,print_all,tag):
    a,b=(m+1)%3,(m+2)%3;start=time.monotonic()
    inp=' '.join(map(str,[z for x in T for z in x]))+chr(10)
    r=subprocess.run([str(H/E),*map(str,(m,R[a],R[b],R[m],R[m]+3,len(T),int(print_all)))],input=inp,text=True,capture_output=True,check=True)
    (H/f'deep_local_fano_productive_replay_{tag}_{E}.log').write_text(r.stdout+r.stderr)
    K=set()
    for l in r.stdout.splitlines():
      if not l.startswith('NEW '):continue
      Y=list(map(int,l.split()[1:]));X=tuple(tuple(Y[j:j+3]) for j in range(0,len(Y),3))
      assert len(X)==R[m]+3 and xor_words(rank1(*x,R) for x in X)==xor_words(rank1(*x,R) for x in T)
      assert X not in K;K.add(X)
    assert r.stdout.splitlines()[-1].startswith('summary ')
    print(tag,E,len(K),r.stdout.splitlines()[-1],r.stderr.strip().replace('\n','; '),round(time.monotonic()-start,3),flush=True)
    return K,r.stderr
E='deep_local_fano_productive_anchor.run'
O='deep_local_fano_novel_essential.run'
if '__main__'==__name__:
    if 'plant' in sys.argv:
      rng=random.Random(13751)
      for it,p in enumerate((5,6,6,7,7,5)):
        R=(5+it%2,5+(it//2)%2,7)
        labels=list(range(1,p+1))+[0,0,0]+[1,2,5][:7-p]
        assert len(labels)==10
        K=list(system_cols(x for x in range(1,1<<10) if not xor_words(labels[j] for j in bits(x))).values())
        assert len(K)==R[2]
        C=[sum(1<<j for j,z in enumerate(K) if z>>i&1) for i in range(10)]
        assert all(C)
        while True:
          A=[rng.randrange(1,1<<R[0]) for _ in C];B=[rng.randrange(1,1<<R[1]) for _ in C]
          if len(system_cols(A))<R[0] or len(system_cols(B))<R[1]:continue
          if len(system_cols(sum(b<<(R[1]*j) for j in bits(a)) for a,b in zip(A,B)))==10:break
        T=tuple(sorted(zip(A,B,C)))
        X,err=run(T,R,2,E,True,f'plant{it}p{p}')
        Y,_=run(T,R,2,O,True,f'plant{it}p{p}')
        assert T in X and X==Y
      print('ALL PLANTS REPLAYED',flush=True)
    else:
      F=json.loads((H/'deep_removals_types_C5_n10_orbits.json').read_text())
      for param in sys.argv[1:]:
        i,m=map(int,param.split(':'));d=F[i]
        X,err=run(d['terms'],d['rank_type'],m,E,False,f'C5_{i}_m{m}')
        if i not in (922,1044,925):
          Y,_=run(d['terms'],d['rank_type'],m,O,False,f'C5_{i}_m{m}')
          assert X==Y
