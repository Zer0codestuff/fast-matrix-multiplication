"""Stationary 313 PSD diagonal discovery with exact fraction-free audit."""
from signed import *
import subprocess
def pd_bareiss(M):
    A=[r[:] for r in M];d=1
    for i in range(len(A)):
        p=A[i][i]
        if p<=0:return False
        for j in range(i+1,len(A)):
            for k in range(j,len(A)):
                x=A[j][k]*p-A[i][j]*A[i][k]
                A[j][k],rem=divmod(x,d)
                assert not rem
        d=p
    return True
def cases():
    (U,V,W),_=native()
    for k in range(63):
        for c,F in enumerate((U,V)):
            Z=[]
            for a,b,w in zip(U,V,W):
                if not w[k]:continue
                q=Q(sum(map(abs,b)),sum(map(abs,a)));Z.append((a,abs(w[k])*q) if not c else (b,abs(w[k])/q))
            G,Da,d=gram(Z,len(F[0]));ix=[i for i,t in enumerate(Da) if t]
            yield [[G[i][j] for j in ix]for i in ix],[Da[i] for i in ix],d
def verify(cs,D):
    traces=[];rat=[]
    for (G,A,d),diag in zip(cs,D,strict=True):
        assert len(diag)==len(G) and all(type(q)==int and q>0 for q in diag)
        den=100000
        M=[[int(i==j)*diag[i]*d-den*g for j,g in enumerate(row)]for i,row in enumerate(G)]
        assert pd_bareiss(M)
        traces.append(Q(sum(diag),den));rat.append(max(Q(a*den,b*d)for a,b in zip(A,diag)))
    q=max(a*b for a,b in zip(traces[::2],traces[1::2]))
    return {'beta_square':Qlist(q),'max_left_K_square':Qlist(max(rat[::2])),'max_right_K_square':Qlist(max(rat[1::2])),
            'certified_positive_definite_blocks':len(traces)}
if __name__=='__main__':
    cs=list(cases());file=P/'diag_opt313.json.gz'
    if '--verify' in sys.argv:
        d=json.loads(gzip.decompress(file.read_bytes()));assert verify(cs,d['diagonals_base100000'])==d['metrics']
    else:
        inp='\n'.join(' '.join(map(str,[len(G),*[float(Q(g,d))for row in G for g in row]]))for G,A,d in cs)
        x=subprocess.run([str(P/'diag_opt')],input=inp,text=True,capture_output=True,check=True)
        D=[list(map(int,l.split()))for l in x.stdout.splitlines()]
        d={'diagonals_base100000':D,'metrics':verify(cs,D)}
        file.write_bytes(gzip.compress(json.dumps(d,separators=(',',':')).encode(),mtime=0))
    print(d['metrics'],math.sqrt(float(Q(*d['metrics']['beta_square']))))
