#!/usr/bin/env python3
"""Exact local upper-rank tests around the ordinary Strassen-squared binary center."""
from local_koszul_bounds import *
from pair49_n12_local_fano import fast_relative,apply_fast
from deep_n10_C5_fano_queue import spectral_score
import argparse

def main(args):
    F=json.loads((H/f'pair49_deep_removals_classified_n{args.radius}{args.classes}.json').read_text())
    w=args.radius-1
    J=H/f'strassen_nested_7_n{args.radius}{args.tag}_local.jsonl';done=set()
    if J.exists():
      for l in J.read_text().splitlines():
        try:u=json.loads(l)
        except json.JSONDecodeError:continue
        if u['closed'] or u.get('models'):done.add(u['type'])
    S=[tuple(map(int,l.split())) for l in (H/'strassen_nested_seed49_5081_7.in').read_text().splitlines()[1:]];assert len(S)==49
    for i,d in sorted(enumerate(F),key=lambda x:(-len(x[1]['masks']),x[0])):
      if i in done or (args.ids and i not in args.ids):continue
      R=d['rank_type'];T=d['terms'];B=threshold_bound(T,R,w+1)
      rec={'type':i,'shape':R,'masks':d['masks'],'closed':B[0]>w,'Koszul':B};tim=time.monotonic()
      if not rec['closed'] and max(R)==w-3:
        scans=[];allowed=[]
        for m in range(3):
          a,b=(m+1)%3,(m+2)%3
          inp=' '.join(map(str,[len(T)]+[row[k] for row in T for k in (m,a,b)]))+chr(10)
          z=subprocess.run([str(H/'local_koszul_line_scan.run'),*map(str,(R[m],R[a],R[b],w-1,1024))],
                           input=inp,encoding='utf-8',capture_output=True,check=True)
          rows=z.stdout.splitlines();word,D,cap,k=rows[-1].split()
          assert word=='complete' and int(cap)==(w-1)*int(D)
          L=[tuple(map(int,x.split())) for x in rows[:-1]]
          assert [v for v,r in L]==list(range(1,1<<R[m]))
          A=[v for v,r in L if r<=int(cap)];assert len(A)==int(k)
          scans.append((m,int(D),L))
          allowed.append(A)
          if len(system_cols(A))<R[m] or (all(r>(w-2)*int(D) for v,r in L) and len(A)<w):
            rec['closed']=True;rec['reason']='directions';break
        rec['scans']=scans
        if not rec['closed']:
          m=min((k for k in range(3) if R[k]==w-3),key=lambda k:spectral_score(T,R,k,allowed))
          a,b=(m+1)%3,(m+2)%3
          inp=' '.join(map(str,[v for x in T for v in x]+[v for k in (a,b,m) for v in (len(allowed[k]),*allowed[k])]))+chr(10)
          engine='deep_local_fano_signal128.run' if max(R[a],R[b],R[m])>8 else 'deep_local_fano_signal_anchor.run'
          argv=[str(H/engine),*map(str,(m,R[a],R[b],R[m],w,len(T),1)),'filters']
          try:
            q=subprocess.run(argv,input=inp,encoding='utf-8',capture_output=True,timeout=args.seconds)
          except subprocess.TimeoutExpired:
            rec['status']='timeout'
          else:
            if q.returncode==4 and 'UNSUPPORTED occupancy' in q.stderr:rec['status']='unsupported occupancy'
            else:
              q.check_returncode();X=[]
              L=q.stdout.splitlines();assert L[-1].startswith('summary ')
              rec['summary']=L[-1];rec['stderr']=q.stderr
              for l in L:
                if not l.startswith('NEW '):continue
                V=list(map(int,l.split()[1:]));Y=tuple(tuple(V[j:j+3]) for j in range(0,len(V),3))
                assert len(Y)==w and xor_words(rank1(*x,R) for x in Y)==xor_words(rank1(*x,R) for x in T)
                X.append(Y)
              rec['closed']=not X;rec['reason']='Fano';rec['models']=X
              if X:
                print('BINARY MODELS',i,len(X),'must transfer',flush=True)
                probe=[]
                for u in d['masks']:
                  M=set(bits(u));r=fast_relative(S,u,d,args.radius)
                  assert {apply_fast(x,r) for x in T}=={S[j] for j in M}
                  Q=[x for j,x in enumerate(S) if j not in M]
                  for v in X:
                    Y=Q+[apply_fast(x,r) for x in v]
                    assert len(Y)==48 and xor_words(rank1(*x,shape) for x in Y)==goal
                    f=member(system_cols(jacobian(Y,shape)),residual(Y,shape,goal))
                    probe.append({'mask':u,'terms_mod2':Y,'compatible_mod4':f})
                    if f:print('MOD4 COMPATIBLE',i,u,flush=True)
                rec['ambient']=probe
      if not rec['closed'] and 'models' not in rec:rec.setdefault('status','low dimension: no proof')
      print(i,R,len(d['masks']),rec['closed'],rec.get('reason'),rec.get('status'),round(time.monotonic()-tim,3),flush=True)
      with J.open('a') as f:print(json.dumps(rec,separators=(',',':')),file=f,flush=True)
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--radius',type=int,default=11);a.add_argument('--classes',default='_nested7')
    a.add_argument('--tag',default='');a.add_argument('--seconds',type=int,default=120);a.add_argument('--ids',type=int,nargs='*')
    main(a.parse_args())
