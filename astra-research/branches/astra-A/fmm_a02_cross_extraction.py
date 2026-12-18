"""Simultaneous rank-one extraction from groups fixed in different tensor roles."""
from fmm_a01_extract import *
from dataclasses import dataclass

@dataclass
class Group:
 mode:int
 ids:tuple
 a:tuple
 B:list
 C:list
 cols:dict
 mod:dict
 masks:dict
 good:dict
 def __init__(self,k,tr,T):
   self.mode=k;self.ids=tuple(tr)
   y=(k+1)%3;z=(k+2)%3
   al=[next(x for x in T[i][k] if x) for i in tr]
   self.a=sc(T[tr[0]][k],1/al[0])
   self.B=[T[i][y] for i in tr]
   self.C=[sc(T[i][z],c) for i,c in zip(tr,al)]
   self.cols={k:[self.a],y:self.B,z:self.C}
   self.mod={i:[tuple(map(calc_mod,t)) for t in s] for i,s in self.cols.items()}
   self.masks={i:gm(v) for i,v in self.cols.items()}
   self.good={i:not model(v,True,False) for i,v in self.mod.items()}
   assert all(self.good[i] or not model(s) for i,s in self.cols.items()),'A01 group already rank-deficient'
 def remove(self,other,T):
   return Group(self.mode,[i for i in self.ids if i not in other.ids],T)

def subspace(X,Y,role,stats):
    x,y=X.cols[role],Y.cols[role]
    a,b=X.masks[role],Y.masks[role]
    if not(a&b) or (len(x)==1 and (a&b)!=a) or (len(y)==1 and (a&b)!=b):return []
    stats['support_gate_passes']+=1
    if X.good[role] and Y.good[role] and not model(X.mod[role]+[tuple(-v%P for v in z) for z in Y.mod[role]],True,False):return []
    stats['modular_gate_passes']+=1
    return model(x+[sc(z,-1) for z in y])

def main(path,out,seconds):
  start=time.monotonic(); shape,T=data(path);R=len(T)
  bymode=[]
  for k in range(3):
    d=defaultdict(list)
    for j,t in enumerate(T):
      f=next(v for v in t[k] if v);d[sc(t[k],1/f)].append(j)
    bymode.append([Group(k,r,T) for _,r in d.items() if len(r)>1])
  ans={}
  for k0,k1 in combinations(range(3),2):
    stats=Counter(groups_k0=len(bymode[k0]),groups_k1=len(bymode[k1]))
    for X0 in bymode[k0]:
      for Y0 in bymode[k1]:
        assert time.monotonic()-start<seconds
        J=set(X0.ids)&set(Y0.ids)
        stats['paired_groups']+=1
        if J:
          combos=((X0,Y0.remove(X0,T)),(X0.remove(Y0,T),Y0))
          stats['pairs_that_share_terms']+=1
        else:combos=((X0,Y0),)
        for X,Y in combos:
          assert not(set(X.ids)&set(Y.ids))
          Z={};nas={i:len(X.cols[i]) for i in range(3)}
          for k in range(3):
            s,t=(k+1)%3,(k+2)%3
            if s not in Z:Z[s]=subspace(X,Y,s,stats)
            if not Z[s]:continue
            if t not in Z:Z[t]=subspace(X,Y,t,stats)
            if not Z[t]:continue
            stats['both_exact_intersections']+=1
            if not (k==X.mode or k==Y.mode): b,c=Z[s][0],Z[t][0]
            else:
              if k==X.mode:
                b,c=next(((b,c) for b in Z[s] for c in Z[t] if ip(b[:nas[s]],c[:nas[t]])),(None,None))
              else:
                b,c=next(((b,c) for b in Z[s] for c in Z[t] if ip(b[nas[s]:],c[nas[t]:])),(None,None))
              if b is None:stats['pairing_obstructed']+=1;continue
            B=mix(X.cols[s],b[:nas[s]]);C=mix(X.cols[t],c[:nas[t]])
            assert B==mix(Y.cols[s],b[nas[s]:]) and C==mix(Y.cols[t],c[nas[t]:])
            L=[x for i,x in enumerate(T) if i not in X.ids+Y.ids]
            def put(g,x,y,z):
               u=[None]*3;u[g]=x;u[(g+1)%3]=y;u[(g+2)%3]=z
               if all(any(v) for v in u):L.append(tuple(u))
            addA=[]
            for g,sv,tv in ((X,b[:nas[s]],c[:nas[t]]),(Y,b[nas[s]:],c[nas[t]:])):
                cs={s:sv,t:tv}
                if k==g.mode:scale=1
                else:
                    a0=next(i for i,j in enumerate(cs[({s,t}-{g.mode}).pop()]) if j)
                    cs[k]=[F(int(i==a0)) for i in range(len(g.ids))]
                    scale=cs[g.mode][0];assert scale
                bet,gam=cs[(g.mode+1)%3],cs[(g.mode+2)%3]
                u=mix(g.B,bet)
                for x,y in remainder(g.B,g.C,u,bet,gam):put(g.mode,g.a,x,y)
                addA.append(sc(mix(g.cols[k],cs[k]) if k!=g.mode else g.a,1/(scale*ip(bet,gam))))
            put(k,add(*addA),B,C)
            arg=dict(fixed_modes=[k0,k1],merged_mode=k,groups=[X.ids,Y.ids],
                   shared_coordinates=[[str(u) for u in w] for w in (b,c)])
            return save(shape,L,T,out,arg,ans)
    ans[f'{k0},{k1}']=dict(stats)
  report=dict(format=shape,old_rank=R,new_rank=None,stats=ans,prime=P,
              coverage='all nontrivial different-mode pairs; if overlap, assign common terms either way',
              input_sha256=hashlib.sha256(path.read_bytes()).hexdigest())
  with out.open('x') as q:json.dump(report,q,indent=2);q.write('\n')
  print(report)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
 assert 1<=a.seconds<=240
 main(a.input,a.output,a.seconds)
