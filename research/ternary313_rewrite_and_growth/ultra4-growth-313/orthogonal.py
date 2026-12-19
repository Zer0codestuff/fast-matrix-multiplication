"""Orthogonal-orbit lower bound using independently checkable rational spectral-dual witnesses."""
from wells import local,P,Q,qr,json,sys,Path,math
from fractions import Fraction
def polar(v,m,n):
    # Left eigenvectors via cyclic Jacobi. Only used for proposing a dual witness.
    M=[v[n*i:n*(i+1)] for i in range(m)]
    H=[[sum(a*b for a,b in zip(u,w)) for w in M] for u in M]
    U=[[float(i==j) for j in range(m)] for i in range(m)]
    for _ in range(50):
      touched=False
      for i in range(m):
       for j in range(i):
        b=H[i][j]
        if abs(b)<1e-13*max(1.,math.sqrt(abs(H[i][i]*H[j][j]))):continue
        theta=.5*math.atan2(2*b,H[i][i]-H[j][j]);c,s=math.cos(theta),math.sin(theta)
        aa,dd=H[i][i],H[j][j]
        for k in range(m):
            if k!=i and k!=j:
                z,w=H[k][i],H[k][j];H[k][i]=H[i][k]=c*z+s*w;H[k][j]=H[j][k]=-s*z+c*w
            z,w=U[k][i],U[k][j];U[k][i]=c*z+s*w;U[k][j]=-s*z+c*w
        H[i][i]=c*c*aa+2*c*s*b+s*s*dd;H[j][j]=s*s*aa-2*c*s*b+c*c*dd;H[i][j]=H[j][i]=0;touched=True
      if not touched:break
    vmax=max(H[i][i] for i in range(m));inv=[1/math.sqrt(H[i][i]) if H[i][i]>max(1e-10,vmax*1e-12) else 0 for i in range(m)]
    T=[[sum(U[i][k]*U[j][k]*inv[k] for k in range(m)) for j in range(m)] for i in range(m)]
    # Denominator N; 32 spare units safely absorb entry rounding.
    N=16384
    J=[round((N-32)*sum(T[i][t]*M[t][j] for t in range(m))) for i in range(m) for j in range(n)]
    return J
def det(M):
    # Bareiss elimination without swapping: all leading minors positive for a strict contraction.
    A=[row[:] for row in M];d=1
    for i in range(len(A)-1):
        p=A[i][i]
        if p<=0:return False
        for j in range(i+1,len(A)):
            for k in range(i+1,len(A)):
                z=A[j][k]*p-A[j][i]*A[i][k];assert z%d==0;A[j][k]=z//d
        d=p
    return A[-1][-1]>0
def verify_one(v,J,m,n):
    N=16384;assert len(v)==len(J)==m*n
    Gram=[[int(i==j)*N*N-sum(J[i*n+k]*J[j*n+k] for k in range(n)) for j in range(m)] for i in range(m)]
    assert det(Gram),'dual witness not a contraction'
    val=sum(a*b for a,b in zip(v,J));assert val>0
    return Q(val,N)
def main():
    import gzip,hashlib
    T=local();dims=[7,7,9]
    file=P/'orthogonal-duals.json.gz'
    if sys.argv[1]=='--verify':
        raw=gzip.decompress(file.read_bytes());J=json.loads(raw)
    else:
        J=[[polar(v,dims[k],dims[(k+1)%3]) for v in m] for k,m in enumerate(T)]
        raw=json.dumps(J,separators=(',',':')).encode();file.write_bytes(gzip.compress(raw,mtime=0))
    V=[[verify_one(v,j,dims[k],dims[(k+1)%3]) for v,j in zip(m,M,strict=True)] for k,(m,M) in enumerate(zip(T,J,strict=True))]
    F=sum(math.prod(t) for t in zip(*V))/(9*63)
    q={'spectral_witnesses':sum(map(len,J)),'uncompressed_digest':hashlib.sha256(raw).hexdigest(),'mean_lower':qr(F)}
    if sys.argv[1]=='--verify':assert q==json.loads((P/'orthogonal313.json').read_text())
    else:(P/'orthogonal313.json').write_text(json.dumps(q,indent=2)+'\n')
    print(float(F),q['spectral_witnesses'])
if __name__=='__main__':main()
