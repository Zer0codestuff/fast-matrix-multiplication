"""Complete rational near-flat catalogue via paired quotient and one augmented elimination."""
import argparse,collections,json,time
from pathlib import Path
import flint,sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--budget',type=int,required=True)
p.add_argument('--target-rank',type=int,required=True);p.add_argument('--missing',type=int,required=True)
p.add_argument('--input',required=True);p.add_argument('--output',required=True);a=p.parse_args()
deadline=time.monotonic()+a.seconds
Z=json.load(open('FMM-A1111-expanded-cross-packet-bank-1.json'));B=Z['bank']
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def rank(M):return flint.fmpq_mat([[str(z)for z in row]for row in M.tolist()]).rref()[1]
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def bit1(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
X,Y=map(read,(Z['bank_coordinates'],Z['target_coordinates']))
Wv=[tuple(x)for x in Z['quotient_classes']];L=[tuple(x)for x in Z['quotient_rows']];idx={v:i for i,v in enumerate(Wv)}
groups=collections.defaultdict(list);zero=[]
for j,v in enumerate(L):
    if any(v):groups[idx[v]].append(j)
    else:zero.append(j)
pool=set();tail=None
for l in Path(a.input).open():
    if l.startswith('R '):
        _,_,mask,_=l.split();pool.add(int(mask,16))
    elif l.startswith('TOTAL '):tail=l.split()
assert tail[1]=='complete'
d1,d2=map(len,B[0])
U=st([sp.Matrix(u)for u,v in B],d1);W=st([sp.Matrix(v)for u,v in B],d2)
P=st([(U[:,j]*W[:,j].T).reshape(d1*d2,1)for j in range(len(B))],d1*d2)
I0=list(X.rref()[1]);F=P[:,I0]*X[:,I0].inv()
assert F*X==P
S=st(Y.columnspace(),Y.rows);V=F*S
XS=[list(map(str,row))for row in X.tolist()];YS=[list(map(str,row))for row in S.tolist()]
M0=[write(V[:,i].reshape(d1,d2))for i in range(V.cols)];r0=[rank(V[:,i].reshape(d1,d2))for i in range(V.cols)]
N=len(Z['quotient_classes']);budget=a.budget
out=[];stats=collections.Counter();parents=[];seen=set()
for mask in sorted(pool,key=lambda M:(-sum(len(groups[i])for i in bit1(M)),M)):
    if time.monotonic()>deadline:break
    bits=list(bit1(mask));q=flint.fmpz_mat([Wv[i]for i in bits]).rank()
    if q!=budget:
        stats['spurious_modular_masks']+=1;continue
    J=sorted(zero+[j for i in bits for j in groups[i]])
    M=flint.fmpq_mat([[row[j]for j in J]+eta for row,eta in zip(XS,YS)])
    E,r=M.rref()
    O=[next(j for j in range(E.ncols())if E[i,j])for i in range(r)]
    a0=[J[j]for j in O if j<len(J)];a1=[j-len(J) for j in O if j>=len(J)]
    stats['maximal_flats']+=1
    if len(a0)>a.target_rank:
        stats['larger_parent_'+str(len(a0))]+=1
        if a.budget==6 and len(a0)==18:parents.append(a0)
        continue
    if len(a0)!=a.target_rank or len(a1)!=a.missing:continue
    key=tuple(a0)
    if key in seen:continue
    seen.add(key)
    out.append(dict(bank_indices=a0,rank=len(a0),missing_slice=M0[a1[0]],missing_slice_rank=r0[a1[0]],
        second_missing_slice=M0[a1[1]],second_rank=r0[a1[1]],
        **(dict(third_missing_slice=M0[a1[2]],third_rank=r0[a1[2]])if len(a1)>=3 else {})))
    if len(out)==1 or len(out)%100==0:print(len(out),dict(stats),flush=True)
d=dict(helpers=Z['helpers'],axis=1,found=len(out),counts=dict(stats),total_modular_closures=len(pool),full_coverage=(stats['maximal_flats']==len(pool)),
       rank_distribution=dict(collections.Counter(z['missing_slice_rank']for z in out)),larger_parents=parents,candidates=out)
with Path(a.output).open('x')as file:json.dump(d,file,separators=(',',':'));file.write(chr(10))
print({k:v for k,v in d.items()if k not in ('candidates','larger_parents')},flush=True)
