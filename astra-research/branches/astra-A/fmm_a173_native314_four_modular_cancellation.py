"""Find +/-1 four-new-product combinations in the old native 314 full-triple span."""
from fmm_a166_native314_fast_integer_triple import *
from math import prod
def main():
  import argparse
  p=argparse.ArgumentParser()
  p.add_argument('native',type=Path);p.add_argument('output',type=Path);p.add_argument('--donors',type=Path,nargs='+',required=True)
  p.add_argument('--inserted',type=Path,nargs='*',default=[]);p.add_argument('--seed',type=int,default=91923);p.add_argument('--prime',type=int,choices=(65519,65521),default=65521);p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
  sh,T=data(a.native);B=[primitive_triple(t) for t in T];L=[w for w,q in B];old=set(L)
  U=set()
  for f in a.donors:
      s,V=srcdata(f);assert s==sh;U.update(primitive_triple(t)[0] for t in V)
  for f in a.inserted:
      Q=json.loads(f.read_bytes())
      for r in Q['results']:
          for t,c,x in r.get('inserted',[]):U.add(tuple(tuple(map(int,v)) for v in t))
  D=sorted(U-old);now=time.monotonic();p0=a.prime;rng=Random(a.seed)
  E=Elim([rep(v,sh,p0) for v in L],p0)
  pairs=[E.reduce(rep(x,sh,p0),trace=True) for x in D];V=[u for u,v in pairs];R=[v for u,v in pairs]
  native=[int(s) for t,s in B];assert all(abs(s)==1 for s in native)
  u=[[rng.randrange(p0) for _ in range(prod([len(x) for x in D[0]]))] for j in range(3)]
  Z=[tuple(sum(a[t]*q for t,q in v.items())%p0 for a in u) for v in V]
  txt=f'{len(Z)} {p0}\n'+'\n'.join(' '.join(map(str,v)) for v in Z)+'\n'
  X=subprocess.run(['./tmp/a172_hash'],input=txt,text=True,capture_output=True,check=True)
  count=Counter();seen=set();C=[]
  def dec(w):
      i,j,b,a=w&4095,(w>>12)&4095,(w>>24)&1,(w>>25)&1
      return [(i,1-2*a),(j,(1-2*a)*(1-2*b))]
  for num,line in enumerate(X.stdout.splitlines()):
      O=list(map(int,line.split()));count['hash_buckets']+=1
      for a0,b0 in combinations(O,2):
          xa,xb=dec(a0),dec(b0)
          for h in (-1,1) if num==0 and int(X.stderr.split()[1])>=2 else (-1,):
             v=tuple(sorted(xa+[(j,h*t) for j,t in xb]))
             if len(set(j for j,s in v))<4:continue
             if v[0][1]<0:v=tuple((j,-s) for j,s in v)
             if v in seen:continue
             seen.add(v);count['four_hash_candidates']+=1
             q={}
             for j,s in v:E.axpy(q,V[j],s)
             if q:continue
             count['exact_modular_quotient']+=1
             b={}
             for j,s in v:E.axpy(b,R[j],s)
             h=Counter(native[j]*x%p0 for j,x in b.items() if x)
             k=max(h.values(),default=0);count['modular_max_cancellations_'+str(k)]+=1
             if k>=5:C.append(v)
  print('four signed circuits mod prime',len(C),count,X.stderr.strip(),flush=True)
  Aq=Elim([rep(v,sh) for v in L]);RR={};top=[];win=None;complete=True
  def get(i):
      if i not in RR:RR[i]=Aq.reduce(rep(D[i],sh),trace=True)
      return RR[i]
  for Q in C:
      if time.monotonic()-now>a.seconds+35:complete=False;break
      a0,b0={},{}
      for j,s in Q:
         u,v=get(j);Aq.axpy(a0,u,-s);Aq.axpy(b0,v,s)
      if a0:continue
      count['exact_four']+=1
      H=Counter(B[i][1]/u for i,u in b0.items() if u)
      for x,n in H.items():
         if n<4:continue
         r=len(B)+4-n;inte=(x.denominator==1 and all((B[i][1]-x*u).denominator==1 for i,u in b0.items()))
         top.append((r,inte,Q,str(x),n))
         if r>313 or not inte:continue
         W=[(t,c-x*b0.get(i,0)) for i,(t,c) in enumerate(B)]
         W.extend((D[j],x*s) for j,s in Q)
         V0=[(tuple(map(F,a)),tuple(map(F,b)),tuple(c*F(x) for x in d)) for (a,b,d),c in W if c]
         assert len(V0)==r
         f=a.output.with_name(a.output.stem+'-EXACT-integer-scheme.json');render(sh,V0,f);win=str(f);break
      if win:break
  with a.output.open('x') as q:json.dump(dict(format=sh,input_rank=len(T),donors=len(D),signed_zero_pairs=X.stderr.strip(),
      exact_modular=len(C),counts=count,modulus=p0,hash_seed=a.seed,complete=complete,best_cases=sorted(top,key=lambda z:(z[0],not z[1],z[2]))[:28],
      explicit_integer_win=win,scope='All four-donor circuits in this catalog with equal absolute donor coefficient magnitudes, arbitrary integer common scale and arbitrary integer rescaling of old directions. Passes necessary count of five old cancellations modulo the prime before exact Q checking.'),q,indent=2);q.write('\n')
  print(dict(exact=count,best=min((z[0] for z in top),default=None),complete=complete,integer=win),flush=True)
if __name__=='__main__':main()
