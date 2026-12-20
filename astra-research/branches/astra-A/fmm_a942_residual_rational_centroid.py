"""Look for new direct-sum splittings of the full open 19-term tensors."""
import collections,glob,itertools,json
from pathlib import Path
import numpy as np
import flint
C=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
G=json.load(open('FMM-A930-rational-widthfive-exact-batch.json'))['open']
H={tuple(z['helpers'])for z in json.load(open('FMM-A928-widthfive-rational-batch-horn.json'))['result']['horn_closed']}
H|={tuple(z['helpers'])for z in json.load(open('FMM-A935-widthfive-fast-horn.json'))if z['closed']}
M={tuple(z['helpers'])for f in glob.glob('FMM-A932-widthfive-retraction-replay-offset*.json')for z in json.load(open(f))}
D={tuple(z['helpers'])for z in json.load(open('FMM-A933-primitive-helper-packets-and-direct-sums.json'))['results']if z['combined_closed']}
def compact(J):
    U=[]
    for k in 'uvw':
        A=flint.fmpq_mat([F[k][j]for j in J])
        V,r=A.rref();Q=[next(j for j in range(A.ncols())if V[i,j])for i in range(r)]
        U.append(np.array([[F[k][i][j]for j in Q]for i in J],dtype=np.int64))
    return np.einsum('pi,pj,pk->ijk',*U,optimize=True)
def conditions(T):
    a,b,c=T.shape;d=a*a+b*b+c*c
    U=np.zeros((2*a*b*c,d),dtype=np.int64);r=0
    for i,j,k in itertools.product(range(a),range(b),range(c)):
        U[r,i*a:(i+1)*a]=T[:,j,k]
        U[r,a*a+j*b:a*a+(j+1)*b]=-T[i,:,k]
        r+=1
        U[r,a*a+j*b:a*a+(j+1)*b]=T[i,:,k]
        U[r,a*a+b*b+k*c:a*a+b*b+(k+1)*c]=-T[i,j,:]
        r+=1
    return U
out=[]
for d in G:
    J=d['helpers']
    if tuple(J)in H|M|D:continue
    T=compact(C+J);U=conditions(T);n=U.shape[1]
    rank=flint.nmod_mat((U%101).tolist(),101).rank()
    row=dict(helpers=J,dims=T.shape,equation_shape=U.shape,centroid_dim_bound=n-rank)
    if n-rank>1:
        V,q=flint.fmpq_mat(U.tolist()).rref()
        row['centroid_dim_exact']=n-q
        row['equation_rref']=[[str(V[i,j])for j in range(n)]for i in range(q)]
    out.append(row)
    if n-rank>1:print(J,T.shape,'centroid',row['centroid_dim_exact'],flush=True)
print('TOTAL',len(out),dict(collections.Counter(d.get('centroid_dim_exact',d['centroid_dim_bound'])for d in out)),flush=True)
with Path('FMM-A942-residual-rational-centroid.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
