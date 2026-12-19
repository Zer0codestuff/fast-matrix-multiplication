"""One physical lambda-only leaf from a priced exact outer mask."""
from pathlib import Path
from scout_E35_A_C_biaggregate_outer import RULES,support,winograd_certificate
import json,sys

def run(shape):
 J=next(P for P in json.loads(Path('B-E35-C-REFINED-PALETTE-cap96-budget4.json').read_text())['wins']if tuple(P['shape'])==shape); assert len(J['repairs'])==1
 M=J['repairs'][0];assert M['new_mask']=='lambda-only' and tuple(M['native_axes'])==(0,1,2)
 W=J['widths'];s=RULES if J['outer']=='Strassen'else winograd_certificate()['outer_signs'];G=support(tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in s),(2,2,2));i=M['term'];V=G[i];K=tuple(M['leaf']);
 mask=[]
 for k in range(3):
    z=(k+1)%3;mask.append({a*K[z]+b for a in range(K[k])for b in range(K[z])if not any(a<W[k][x]and b<W[z][y]for x,y in V[k])})
 a,b,c=K;d=a//2;t,w=M['u'],M['C_width'];assert not mask[0] and not mask[1];mC=mask[2];r0={i//a for i in mC};c0={i%a for i in mC};assert len(r0)*len(c0)==len(mC)and len(r0)>=2*t+1 and len(c0)==w
 # Materialize the exact priced footprint first. If the physical
 # wrapper has one more absent C row it is legal to clip on replay.
 r0=set(sorted(r0)[-(2*t+1):]);mC={i*a+j for i in r0 for j in c0}
 X=set(range(1,t+1));seq=list(range(4,t+1))+[1,2,3][:max(0,min(3,t))];assert len(set(seq))==t
 J0=seq[:w];L={d}|X|{d+i for i in X};S={d+i for i in J0}
 def order(positions,chosen,size):
    A=iter(sorted(set(range(size))-chosen));B=iter(sorted(chosen));return [next(B)if i in positions else next(A)for i in range(size)]
 O=dict(rank=M['rank'],order_short=order(c0,S,a),order_long=order(r0,L,c),outer_shape=shape,source_mask='lambda-only guarantee');P=dict(shape=K,A_holes=[],B_holes=[],C_holes=sorted(mC));pre=f'B-E35-{"x".join(map(str,shape))}-lambda-only';Path(pre+'-mask-certificate.json').write_text(json.dumps(P,indent=2)+'\n');Path(pre+'-recipe.json').write_text(json.dumps(O,indent=2)+'\n');print(pre,'uniform dimensions',d,t,w,'price',M['rank'],flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1].split('x'))))
