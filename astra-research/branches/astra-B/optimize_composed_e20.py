"""Refine exact composed E20 39x43x53 and compare lower-rank vs lower-cost tails."""
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
import json,random,sys
from compose_e20_additive import build,audit_archive
from e20_lane_adjoint import synth
from fast_exact_trace_merge import merge

def run():
 shape,T,out,W,origin,M=build();a,b,c=shape;r=len(W)
 s,J,o,V,*_=M;main0=sum(sum(t.live(y)[1].values()) for t,y in zip(J[:2],o[:2]))
 mainC=min(sum(synth(J[2],o[2],V,v)[0].live(synth(J[2],o[2],V,v)[1])[1].values()) for v in ('one','small'))
 main_linear=main0+mainC
 menus=[]
 for p,(x,p0) in enumerate(zip(T,out)):
    group=[(x,p0,[F(1)]*r,{})]
    for style in (True,False):group.append(merge(x,p0,style))
    menus.append(group)
    print('merged phase',p,[z[3] for z in group],flush=True)
 C={};best=None
 for label in ('000','111','121','221','222'):
    choice=[menus[p][int(k)] for p,k in enumerate(label)]
    P=[dict(A=r['A'],S=r['S']) for _,r in (t.live(o) for t,o,_,_ in choice[:2])]
    l=sum(sum(p.values()) for p in P);V=[a*b*c*w for a,b,c,w in zip(*(q[2] for q in choice),W,strict=True)]
    t,o,_,_=choice[2]
    for mode in ('one','small'):
       A,O=synth(t,o,V,mode);_,u=A.live(O)
       linear=l+sum(u.values());key=label+'-'+mode
       C[key]=dict(linear=linear,split=P+[dict(A=u['A'],S=u['S'])])
       if best is None or linear<best[0]:best=(linear,key,choice,V,A,O)
       print(key,linear,flush=True)
 assert best
 lin,label,choice,V,T0,O0=best
 Y=[t for t,_,_,_ in choice];Z=[o for _,o,_,_ in choice];W=V
 g=random.Random(63126)
 for _ in range(3):
    i0=[[F(g.randint(-3,4),g.randint(1,5)) for _ in range(t.n)] for t in Y[:2]]
    med=[x*y for x,y in zip(Y[0].evaluate(i0[0],Z[0]),Y[1].evaluate(i0[1],Z[1]),strict=True)]
    ref=[sum(i0[0][i*b+j]*i0[1][j*c+k] for j in range(b)) for k in range(c) for i in range(a)]
    assert T0.evaluate(med,O0)==ref
 D=audit_archive(Y,Z,W)
 q=c-s[2];classic_tail_rank=a*b*q;classic_tail_linear=a*q*(b-1)
 alt_r=len(M[3])+classic_tail_rank;alt_c=main_linear+classic_tail_linear
 def cost(r,l,k):return r*(2*k-1)+l
 def margin(k):return { 'classical':cost(a*b*c,a*c*(b-1),k),
                        'rank_optimized':cost(r,lin,k),'classical_tail':cost(alt_r,alt_c,k) }
 result=dict(shape=shape,products=r,linear=lin,best=label,full_costs=C,based_on_original_source=origin,
       dense_output_checks=3*a*c,**D,main_E20=dict(shape=s,products=len(M[3]),linear=main_linear),
       alternate_classical_tail=dict(shape=[a,b,q],products=classic_tail_rank,linear=classic_tail_linear,
                    combined_products=alt_r,combined_linear=alt_c),
       normalized_block_costs={k:margin(k) for k in (1,2,3,4,5,6,7,8,9)})
 Path('E20-COMPOSED-39x43x53-PORTFOLIO.json').write_text(json.dumps(result,indent=2)+'\n');print({k:v for k,v in result.items() if k not in ('full_costs','based_on_original_source')},flush=True)
if __name__=='__main__':run()
