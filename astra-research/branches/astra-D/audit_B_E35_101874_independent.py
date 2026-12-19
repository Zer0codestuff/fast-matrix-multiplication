"""Independent integer Winograd stencil and exact uneven P4 hole ownership."""
from pathlib import Path
from itertools import product
import json
B=Path('../astra-B')
f=B/'66x69x53_m101874_Q_B-E35-partial-anchor-outer-hierarchy.json'
D=json.loads(f.read_text());width=D['widths']
e=[tuple(int(i==j)for i in range(4))for j in range(4)]
p=[tuple(int(i==j)for i in range(7))for j in range(7)]
def s(*v):return tuple(map(sum,zip(*v)))
def neg(v):return tuple(-i for i in v)
a,b,c,d=e;e0,f0,g,h=e
s1=s(c,d);s2=s(s1,neg(a));s3=s(a,neg(c));s4=s(b,neg(s2))
t1=s(f0,neg(e0));t2=s(h,neg(t1));t3=s(h,neg(f0));t4=s(t2,neg(g))
A=[a,b,s4,d,s1,s2,s3];B0=[e0,g,h,t4,t1,t2,t3]
u1=s(p[0],p[1]);u2=s(p[0],p[5]);u3=s(u2,p[6]);u4=s(u3,neg(p[3]));u5=s(u3,p[4]);u6=s(u2,p[4]);u7=s(u6,p[2])
C=list(zip(u1,u4,u7,u5)) # trace orientation 11,21,12,22
R=list(zip(A,B0,C))
target={(2*i+j,2*j+k,2*k+i) for i,j,k in product(range(2),repeat=3)}
for i,j,k in product(range(4),repeat=3):
    assert sum(a[i]*b[j]*c[k]for a,b,c in R)==((i,j,k) in target)
def leg(U,leg,i,j):
    return [(u,v,z)for u,v in product(range(2),repeat=2)if (z:=U[2*u+v]) and i<width[leg][u] and j<width[(leg+1)%3][v]]
terms=[]
for k,(G,L)in enumerate(zip(R,D['leaves'])):
    ext=tuple(min(max(width[j][u//2]for u,x in enumerate(G[j])if x),max(width[j][u%2]for u,x in enumerate(G[(j-1)%3])if x))for j in range(3))
    assert ext==tuple(L['local_shape'])
    E=[(i,j)for i,j in product(range(ext[2]),range(ext[0]))if not leg(G[2],2,i,j)]
    if k==5:
        assert G[2]==(0,1,1,1)
        assert E==[(u,v)for u in range(18,35)for v in range(32,34)]
        assert [i*ext[0]+j for i,j in E]==L['holes']['2']
        assert L['permutation']==[0,1,2] and not L['holes']['0'] and not L['holes']['1']
    terms.append(L['rank'])
assert sum(terms)==D['rank']==101874
assert sum(terms[:5]+[17991]+terms[6:])==D['prior']==101876
P={'shape':D['shape'],'outer_equations':64,'term_id':5,'term_stencil':R[5],'hole_rows_cols_trace':[[18,34],[32,33]],'hole_count':34,'local_shape':D['leaves'][5]['local_shape'],'leaf_ranks':terms,'rank':sum(terms),'previous_same_stencil_rank':D['prior']}
Path('audit_B_E35_101874_independent.json').write_text(json.dumps(P,indent=2)+'\n')
print(P,flush=True)
