from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f303-replay'))
from check_macro_operator import U,V,C,state,kron,brent,kernel,flatten,gram_rows

def bareiss_positive(K):
    A=[list(row) for row in K]
    d=1; piv=[]
    for i in range(len(A)):
        p=A[i][i];assert p>0
        piv.append(p)
        for j in range(i+1,len(A)):
            for k in range(i+1,len(A)):
                val=A[j][k]*p-A[j][i]*A[i][k]
                z,r=divmod(val,d);assert r==0
                A[j][k]=z
        d=p
    return piv

def signed_cert(G,n):
    lines=Path(__file__).with_name('signed_even_allocations.tsv').read_text().splitlines()
    D=int(lines[0]);H=[[D*x for x in row] for row in G];alloc={}
    for l in lines[1:]:
        a,b,c,d,z=map(int,l.split());assert (a,b,c,d) not in alloc
        alloc[a,b,c,d]=z
    count=0;negative=0
    for i,ip,j,jp in product(range(n),repeat=4):
        if not (i<ip and j<jp):continue
        a,b,c,d=i*n+j,ip*n+jp,i*n+jp,ip*n+j
        s=D*(G[a][b]+G[c][d]);z=alloc.pop((a,b,c,d))
        H[a][b]=H[b][a]=z
        H[c][d]=H[d][c]=s-z
        count+=1;negative+=int(z<0)+int(s-z<0)
    assert not alloc
    for a,b in product(range(n*n),repeat=2):
        i,j=divmod(a,n);ip,jp=divmod(b,n)
        if i==ip or j==jp:assert H[a][b]==D*G[a][b]
        else:
            c,d=i*n+jp,ip*n+j
            assert H[a][b]+H[c][d]==D*(G[a][b]+G[c][d])
    b=F('4.894320750');S=2*b**4
    K=[[S.numerator*D*int(i==j)-S.denominator*h for j,h in enumerate(row)]
       for i,row in enumerate(H)]
    piv=bareiss_positive(K)
    return b, len(piv), count, negative

def lower(B,witness):
    x,y,z=witness;n=len(B)
    c=sum(B[a][b][c]*x[a]*y[b]*z[c] for a,b,c in product(range(n),repeat=3))
    den=2
    for w in witness:den*=sum(u*u for u in w)
    norm_sq=F(c*c,den)
    b=F('4.894320748');assert norm_sq>b**4
    return b,norm_sq

def main():
    s=list(zip(U,V,C));gs=(0,3,2,3,2,1,1)
    m=[tuple(kron(x,y) for x,y in zip(o,state(t,g))) for o,g in zip(s,gs) for t in s]; E=kernel(m)
    assert brent(m,4)==4096
    assert all(E[x][i][j]==E[x^5][i^5][j^5] for x,i,j in product(range(16),repeat=3))
    I=[i for i in range(16) if i<(i^5)]
    def reduced(e,f):
        return [[[sum((-1)**(e*b+f*c)*E[x][i^(5*b)][j^(5*c)]
                      for b,c in product(range(2),repeat=2)) for j in I] for i in I] for x in I]
    # Blocks B here are sqrt(2) times the actual trilinear kernel components.
    odd_cert=[]
    for e,f,k in ((0,1,2),(1,0,1),(1,1,2)):
        B=reduced(e,f)
        F0=[[B[x][i][j] for x,i,j in product(range(8),repeat=3) if [x,i,j][k]==l]
            for l in range(8)]
        G=gram_rows(F0)
        piv=bareiss_positive([[200*int(i==j)-g for j,g in enumerate(row)] for i,row in enumerate(G)])
        odd_cert.append({'tag':[e^f,e,f],'partition':k,'positive_pivots':len(piv),'operator_bound':10})
    B=reduced(0,0)
    G=gram_rows(list(zip(*flatten(B))))
    bmax,np,nr,nneg=signed_cert(G,8)
    witness=[[545361329, 388017430, 195418965, 65260848, 73656329, 218620697, 545983369, 397816343], [547108765, 415715036, 121157987, 143844994, 129590435, 142104368, 535941889, 410196693], [481642288, 463356181, 131427842, 132218170, 67124405, 199827381, 623645468, 291884390]]
    bmin,lower_sq=lower(B,witness)
    assert lower_sq>400
    print(json.dumps(dict(status='PASS',macro_Brent=4096,macro_xor5=True,odd_certificates=odd_cert,
                          reduced_dimensions=[8,8,8],signed_rectangles=nr,negative_entries=nneg,
                          exact_PD_pivots=np,lower_rank_one_witness=witness,
                          macro_per_level_beta_lower=str(bmin),macro_per_level_beta_upper=str(bmax)),indent=2))
if __name__=='__main__':main()
