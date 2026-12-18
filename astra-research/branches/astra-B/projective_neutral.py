"""Explore neutral projective basis exchanges and then eliminate an old direction."""
from pathlib import Path
from projective_public import *
import random,subprocess,sys,json

def candidates(V):
 p='\n'.join([str(len(V)),*(' '.join(map(str,v)) for v in V)])+'\n'
 out=subprocess.run(['./projective_intersections.run'],input=p,stdout=subprocess.PIPE,text=True,check=True).stdout.splitlines();ct,quads,edges=map(int,out[0].split());R=[]
 for line in out[1:]:
    z=list(map(int,line.split()));h=tuple(z[:16]);K=list(zip(z[17::2],z[18::2],strict=True));assert len(K)==z[16]
    if max(map(abs,h))>4:continue
    rr=[]
    for i,j in K:
        x,y=coeff(V[i],V[j],h);rr.append((i,j,len(V),x,y))
        x,y=coeff(h,V[i],V[j]);rr.append((len(V),i,j,x,y))
        x,y=coeff(h,V[j],V[i]);rr.append((len(V),j,i,x,y))
    R.append((h,K,rr))
 return R

def run(phase,nstates,seed):
 V,g,alias=directions(phase);T={i for i,f in alias};opt=[i for i in range(16,len(V)) if i not in T];U=set(range(len(V)));state=lambda v:frozenset(v[i] for i in opt);Q=deque([(0,V,[])]);Seen={state(V)}
 rng=random.Random(seed);trials=0;good=[]
 while Q and trials<nstates:
    depth,W,hist=Q.popleft();L=rules(W);trials+=1
    if trials%5==1:print(phase,'visited',trials,'queued',len(Q),'neutral depth',depth,flush=True)
    front=[]
    for o in opt:
        S=U-{o};G,P=closure(L,len(W),S)
        if T<=G:
            good.append(dict(deleted=o,history=hist,V=W,alias=[(i,str(s)) for i,s in alias],recipe=[(z,[(i,str(x)) for i,x in rr]) for z,rr in P]));print('ADD-PROJECTIVE',phase,depth,trials,flush=True);break
        front.append((o,S,G))
    if good:break
    R=candidates(W);rng.shuffle(R);rng.shuffle(front)
    for o,S,G in front:
        for h,K,E in R:
            if not any(i in G and j in G for i,j in K):continue
            if not any((i in G and j in S-G) or (j in G and i in S-G) for i,j in K):continue
            GG,P=closure(L+E,len(W)+1,S|{len(W)})
            if T<=GG:
                W2=W.copy();W2[o]=h;z=state(W2)
                if z not in Seen:
                    Seen.add(z);Q.append((depth+1,W2,hist+[(o,h)]))
 print('result',phase,trials,len(Seen),len(good),flush=True)
 P=dict(phase=phase,visited=trials,states_seen=len(Seen),want=nstates,seed=seed,solutions=good)
 Path(f'PROJECTIVE-NEUTRAL-{phase}-{nstates}-{seed}.json').write_text(json.dumps(P,separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else 'Pt',int(sys.argv[2]) if len(sys.argv)>2 else 30,int(sys.argv[3]) if len(sys.argv)>3 else 15)
