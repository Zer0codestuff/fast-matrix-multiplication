"""Finite exact projective 2->1 closure expansion (one new direction)."""
from pathlib import Path
from projective_public import *
import subprocess,sys

def run(phase):
 V,g,alias=directions(phase);T={i for i,f in alias};opt=[i for i in range(16,len(V)) if i not in T];L=rules(V);U=set(range(len(V)));p='\n'.join([str(len(V)),*(' '.join(map(str,v)) for v in V)])+'\n'
 out=subprocess.run(['./projective_intersections.run'],input=p,stdout=subprocess.PIPE,text=True,check=True).stdout.splitlines();ct,quads,edges=map(int,out[0].split());R=[];print(phase,'candidates',ct,'coplanar rank3 quadruples',quads,flush=True)
 for line in out[1:]:
    z=list(map(int,line.split()));h=tuple(z[:16]);K=list(zip(z[17::2],z[18::2],strict=True));assert len(K)==z[16]
    rr=[]
    for i,j in K:
        x,y=coeff(V[i],V[j],h);rr.append((i,j,len(V),x,y))
        x,y=coeff(h,V[i],V[j]);rr.append((len(V),i,j,x,y))
        x,y=coeff(h,V[j],V[i]);rr.append((len(V),j,i,x,y))
    R.append((h,K,rr))
 assert len(R)==ct
 good=[];t=0;cc=0
 # Include improved circuits with no new line, although the initial single-deletion checks were negative.
 for dd in combinations(opt,2):
    S=U-set(dd);G,B=closure(L,len(V),S);t+=1;added=False
    if T<=G:good.append(dict(deleted=dd,helper=None,recipe=[(z,[(i,str(x)) for i,x in rr]) for z,rr in B]));continue
    for h,K,E in R:
        if not any(i in G and j in G for i,j in K):continue
        if not any((i in G and j in S-G) or (j in G and i in S-G) for i,j in K):continue
        cc+=1;G2,B2=closure(L+E,len(V)+1,S|{len(V)});
        if T<=G2:good.append(dict(deleted=dd,helper=h,recipe=[(z,[(i,str(x)) for i,x in rr]) for z,rr in B2]));added=True
    if t%100==0:print('cuts',t,'probes',cc,'successes',len(good),flush=True)
 print('done',phase,t,cc,len(good),flush=True)
 P=dict(phase=phase,old_dirs=len(V),candidates=ct,quads=quads,edges=edges,cuts=t,probes=cc,solutions=good)
 Path(f'PROJECTIVE-PATCH-{phase}.json').write_text(json.dumps(P,separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else 'Pt')
