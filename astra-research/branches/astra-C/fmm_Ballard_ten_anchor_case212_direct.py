"""A fraction-free universal square certificate for Ballard C414 case 212."""
from pathlib import Path
H=Path('fmm_Ballard_ten_anchor_exact_audit.py').read_text();exec(H[:H.index("for ix in ('206','254'):")]);
Z=json.loads(Path('C-FMM-547-Ballard-ten-anchor-square-candidate-chart.json').read_text())['212'][0];V=reconstruction(Z);assert Z['dims']==[7,6,6];m=7;b=c=6;k=3
l=Matrix([Z['hyperplane']]);assert list(l)==[0,-1,1,0,0,0,0]
x=symbols('a:'+str(m));y=symbols('y:'+str(m-1));x0=list(x);x0[1]=x[2]-1;Y0=l.nullspace();Y=sum((v[t]*M*y[j] for j,v in enumerate(Y0) for t,M in enumerate(V)),Matrix.zeros(b,c));
O=Matrix.eye(b);O[3,1]=-1;O[4,2]=-1;I=list(range(3,6));J=[0,2,4];J0=[1,3,5];I0=list(range(3));X=O*sum((u*M for u,M in zip(x0,V)),Matrix.zeros(b,c));A=X[I,J];assert A.det()==1
R=Matrix.eye(c)[:,J0]-Matrix.eye(c)[:,J]*A.inv()*X[I,J0];P=Matrix.eye(b)[I0,:]-X[I0,J]*A.inv()*Matrix.eye(b)[I,:];L1=(O*Y*R).applyfunc(expand);L2=(P*O*Y).applyfunc(expand)
# For a hypothetical anchor, rank X<=3 from the basis construction and the unit pivot shows rank precisely3.
# P,R are therefore full left/right kernels, and entries below are principal observation identities.
q=-y[3]+y[4]+y[5];assert L1[[3,4],[0,1]]==Matrix([[q,0],[0,q]])
zz={y[0]:0,y[1]:0,y[4]:0};assert L2[0,0]==y[0] and L2[1,0]==y[1] and L2[2,2]==y[1]+y[4]
assert L1[1,0].subs(zz)==y[3] and L1[0,2].subs(zz)==y[2]
assert L1[3,0].subs({**zz,y[2]:0,y[3]:0})==y[5]
# In particular the combined observation has rank6 for every chart parameter.
F={'ids':Z['ids'],'mode':Z['mode'],'coords':Z['coords'],'hyperplane':list(l),'pivot_rows':I,'pivot_columns':J,'pivot_det':1,'observed_dimension':m-1,'square_form':str(q),'tensor_rank':10};print(F);Path('C-FMM-564-Ballard-ten-case212-direct.json').write_text(json.dumps({a:(list(map(int,b)) if isinstance(b,list) and all(t.is_Integer for t in b) else b) if a=='hyperplane' else b for a,b in F.items()},indent=2))
