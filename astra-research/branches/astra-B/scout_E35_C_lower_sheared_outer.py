"""Matched two-axis exact outer gauge portfolio for C-lower odd leaves."""
from itertools import product,permutations,combinations
from pathlib import Path
import json,sys,time
from scout_E35_triple_staircase_outer_palette_v2 import newterm,support,r1,RULES,winograd_certificate,rank_table,HERE,check
from scout_E35_outer_band_shears import modify
from compare_B_mask_projection_fixedpoint import close

def run(nshapes=90):
 t0=time.monotonic();L=rank_table();J=json.loads((HERE/'B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-cap96-budget20.json').read_text());A=L.copy()
 for k,r,p in J['all_same_stencil_old_updates']:k=tuple(k);A[k]=min(A[k],r)
 O=close(A)
 for W in J['wins']:k=tuple(W['sorted_shape']);A[k]=min(A[k],W['new'])
 L=close(A)
 J2=(HERE/'B-E35-TRIPLE-STAIRCASE-OUTER-PALETTE-v2-cap96-budget20.json');new0=json.loads(J2.read_text())if J2.exists()else J
 plans={tuple(map(tuple,W['widths']))for W in (J['wins']+new0['wins'])[:nshapes] if W['outer'] in ('Strassen','Winograd')}
 S=[('Strassen',RULES),('Winograd',winograd_certificate()['outer_signs'])];S=[(name,tuple((a,b,(c[0],c[2],c[1],c[3]))for a,b,c in T))for name,T in S]
 shifts=[[(k,i,j,e)for i,j in permutations(range(2),2)for e in(-1,1)]for k in range(3)];moves=[()]+[(x,)for G in shifts for x in G]+[(x,y)for i,j in combinations(range(3),2)for x,y in product(shifts[i],shifts[j])]
 P={};total=replace=nmat=0;types=[]
 for name,T in S:
    seen=set();count=0
    for M in moves:
        Q=T
        for m in M:Q=modify(Q,(2,2,2),*m)
        V=support(Q,(2,2,2))
        if V in seen:continue
        seen.add(V);check(Q,(2,2,2));count+=1
        for W in sorted(plans):
            D=tuple(map(sum,W));K0=tuple(sorted(D));A=P.setdefault(K0,[O[K0],L[K0],None,None]);total+=1
            R=[newterm(L,U,W)for U in V];p=sum(a for a,b,c in R);q=sum(b for a,b,c in R);replace+=sum(c is not None for a,b,c in R)
            if p<A[0]:A[0]=p;A[2]={'widths':W,'outer':name,'shape':D,'shears':M}
            if q<A[1]:A[1]=q;A[3]={'widths':W,'outer':name,'shape':D,'shears':M,'repairs':[dict(term=j,**z)for j,(x,y,z)in enumerate(R)if z]}
    types.append((name,count));print(name,count,total,replace,round(time.monotonic()-t0,1),flush=True)
 V=[dict(sorted_shape=k,old=o,new=n,gain=o-n,baseline_before_gauges=L[k],**W)for k,(o,n,P,W)in P.items()if W and n<o];V.sort(key=lambda t:(-t['gain'],t['sorted_shape']))
 J0=dict(placements=total,distinct_shapes=len(P),unique_exact_stencils=types,patch_count=replace,wins=V,strict=len(V),seconds=time.monotonic()-t0,scope='same matched exact GL2 outer one/two-axis gauge palette at previous measured target widths; new C-lower vs no C-lower on each gauge; only reports new strict rank over already archived cap96 bound, not a global catalog bound')
 (HERE/f'B-E35-C-LOWER-SHEARED-OUTER-CAP96-{nshapes}.json').write_text(json.dumps(J0,indent=2)+'\n');print({k:v if k!='wins'else v[:6]for k,v in J0.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 90)
