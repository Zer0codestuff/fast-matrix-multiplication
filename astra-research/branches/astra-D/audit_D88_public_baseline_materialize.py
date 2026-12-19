"""Reconstruct the strong public-Perminov control from inspectable exact sources (small fallback delta explicit)."""
import json,gzip,hashlib,time,sys
from itertools import product
from fractions import Fraction as F
from collections import Counter
import audit_D88_grouped_leaf_provenance as M
from audit_D43_materialize_dyadic_6d_witness import D0 as D,E,save,orient,outer_mats,kron,composed
from audit_D41_public_leaf_export import normal
from audit_D65_joint_all_axes_coordinate_descent import prices,shape
from audit_D57_common_group_missing_axis_two_shears import exact
from verify_tensor import read as brent
from sympy import Matrix
BANK={};FILES={}
ROOT=D.parents[2]
def filepin(shape,path):
    q,Z,ring,layout,sha=brent(path);assert ring=='Q' and layout=='trace'
    U=[(w,(x,y,z))for w,x,y,z in Z];assert q==shape;BANK[shape]=(q,U);FILES[shape]=(str(path.relative_to(ROOT)),sha);return q,U
def export(path,kind,sha):
    raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==sha;J=json.loads(gzip.decompress(raw)if raw.startswith(b'\x1f\x8b')else raw);S=tuple(J['n']);n=J['m'];L=[]
    for i in range(n):
        U=[];w=F(1)
        for k in 'uvw':
            X=J[k+'_sparse'];X=X[i]if isinstance(X,list)else X[str(i)];pairs=X if isinstance(X,list)else list(zip(X['i'],X['c'],strict=True));g,T=normal(((int(j)%S[2])*S[0]+int(j)//S[2] if kind=='He' and k=='w' else int(j),F(v))for j,v in pairs);assert g;w*=g;U.append(T)
        L.append((w,tuple(U)))
    stem='x'.join(map(str,S))+f'_m{n}_Q_D88-{kind}-public.txt.gz';h0=save(D/stem,S,n,L);BANK[S]=(S,L);FILES[S]=(stem,h0);print('export',S,n,stem,h0,flush=True)
def source(q,s):
    R=orient(M.primary(s),q);BANK[shape(q)]=R;FILES[shape(q)]=(s,'primary literal exact');return R
def leaf(q):
    h=shape(q);assert h in BANK,h
    R=orient(BANK[h],q);return R[1],FILES[h]
def build_base():
    for q,s in [
        ((3,3,3),'known/section3/3x3x3-r23-laderman_1976-b173cf2.json'),
        ((2,3,6),'constructed/section6/2x3x6-r30-hk71-1456e77.json'),
        ((3,3,6),'known/section6/3x3x6-r40-smirnov13-d246191.json'),
        ((3,5,6),'known/section6/3x5x6-r68-perminov_ZT-9a0b424.json'),
        ((2,3,4),'constructed/section4/2x3x4-r20-hk71-89186e6.json')]:source(q,s)
    X=kron(orient(BANK[(2,3,4)],(2,4,3)),BANK[(3,3,6)]);assert X[0]==(6,12,18) and len(X[1])==800;BANK[X[0]]=X;FILES[X[0]]=('naked Kronecker of 20×40','800 exact')
    for R,F0,k,q,t in [
      ((6,11,18),'known/section11/2x3x11-r55-perminov_ZT-af163c4.json',(3,1,6),(2,11,3),742),
      ((6,12,24),'known/section8/2x4x8-r51-perminov_ZT-4f864e0.json',(3,3,3),(2,4,8),1029)]:
        Q,U=orient(M.primary(F0),q);v,W,p=M.produce('D88-exact-public-bud-leaf',Q,U,[[y]*x for x,y in zip(Q,k)],leaf,target=t);assert v==R;BANK[R]=(v,W);FILES[R]=(p.name,hashlib.sha256(gzip.decompress(p.read_bytes())).hexdigest())
    export(D/'D88-Orly-6x11x24-r950.json','Orly','0cec4bee65701f44149462e71021fe58abd2baba7e82e757fd90da6a7fc61a3a')
    export(D/'D88-He-20x23x23_m5495_Q.json.gz','He','a14d42e9145c55b1f380abc61fa8b3f4f7fb48e96adbc7a08fa44739d7455deb')
    t0=json.loads((E/'E49-strassen-unbalanced-expanded_astra-d10-cap96.json').read_text());r=next(q for q in t0['winners']if q[:3]==[12,23,42]);a,b,c,pri,R,x,y,z,i,*u=r;q=tuple(r[:3]);J=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())[i];G=[J['flags'][j][1][v][1]for j,v in enumerate(u[:3])]
    Q,U=outer_mats(J['source']['file'],(0,1,2),G);W=[(n-w,w)for n,w in zip(q,(x,y,z))];Y=[];profile=[]
    for s,k,n,w,Z in composed(Q,U,W,lambda h:orient(BANK[shape(h)],h)):Y.append((w,Z));profile.append(k)
    assert len(Y)==6300;name='12x23x42_m6300_Q_D88-Strassen-budget-replay.txt.gz';sha=save(D/name,q,len(Y),Y);BANK[q]=(q,Y);FILES[q]=(name,sha);print('6300 exact Strassen control', name,sha,flush=True)
def final():
    J=json.loads((D/'audit_D88_F50_gauged_balanced_control_result.json').read_text());C=next(q['best']for q in J['branches']if q['shape']==[46,86,57]);S,U=outer_mats(J['source'],tuple(C['outer_permutation']),C['gauges'])
    W=C['partitions'];R,P=M.groups(S,U,W,C['grouped']);print('all lower leaf histogram',Counter(shape(x)for j,g,x in R), flush=True)
    lib={(12,22,23):E/'12x22x23_m3414_Q_F46-Orly-public.txt.gz',(20,22,23):E/'20x22x23_m5235_Q_F63-Sidebottom-public.txt.gz',(22,22,23):ROOT/'.local/odd2/22x22x23_m5413_Q.txt.gz',(22,23,23):ROOT/'.local/odd1/22x23x23_m5700_Q.txt.gz'}
    for z in R:
        k=shape(z[2]); 
        if k not in BANK:
           p=lib.get(k)
           if p is None:print('needs unexplored singleton leaf',z[2],prices[k],flush=True);continue
           filepin(k,p)
    miss=[z for z in R if shape(z[2])not in BANK]
    out=dict(orientation=C['orientation'],outer=J['source'],gauges=C['gauges'],partitions=W,price_table_rank=C['rank'],leaves=[(z[2],prices[shape(z[2])],FILES.get(shape(z[2])),len(BANK[shape(z[2])][1]) if shape(z[2])in BANK else None)for z in R],missing=miss,exact_outer_positions=1600,comparator_upper=sum(len(BANK[shape(h)][1]) if shape(h)in BANK else 0 for j,g,h in R))
    (D/'audit_D88_public_baseline_leaf_inventory.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items()if k!='leaves'},flush=True)
    # User's priorities favor exact covered structure over another huge redundant archive.
    if 'count'in sys.argv and not miss:M.count_plan(S,U,W,leaf,C['grouped'])
if __name__=='__main__':build_base();final()
