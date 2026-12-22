from pathlib import Path
from itertools import combinations
import hashlib,json
import numpy as np
P=Path(__file__).parent
raw=(P/'binary_distinct_profile_candidate.json').read_bytes()
sha=hashlib.sha256(raw).hexdigest()
assert sha=='09bde805a0a39242026c9b568a3811a47a37b6a4ff8f3f86752cab61985af7a8'
X=json.loads(raw)
U=np.array(X['field2_gram_block_factors'],dtype=np.int64)
A=np.array(X['offdiagonal_adjacency'],dtype=np.int64)
assert U.shape==(5,6,6) and A.shape==(30,30)
assert np.all((U==0)|(U==1)) and np.all((A==0)|(A==1))
assert np.array_equal(A,A.T)
allU=U.reshape(30,6)
G=allU@allU.T%2;site=np.repeat(np.arange(5),6)
assert np.array_equal(A, G*(site[:,None]!=site[None,:]))
def echelon(A,p):
    A=A.copy()%p;n,m=A.shape;k=0;scale=1
    for j in range(m):
        q=np.flatnonzero(A[k:,j])
        if not len(q):continue
        i=k+int(q[-1])
        if i!=k:
            scale=-scale
            A[[k,i]]=A[[i,k]]
        d=int(A[k,j]);scale=scale*d%p
        A[k]=(A[k]*pow(d,-1,p))%p
        A[k+1:]=(A[k+1:]-A[k+1:,j:j+1]*A[k:k+1])%p
        k+=1
        if k==n:break
    return k,scale
assert all(echelon(a,2)[0]==6 for a in U)
assert echelon(G,2)[0]==6
for i,j in combinations(range(5),2):assert echelon(A[i*6:i*6+6,j*6:j*6+6],2)[0]==6
p=X['prime'];lam=X['weights'];assert p==101 and lam==list(range(5))
O=[]
for i in range(5):
    M=np.zeros_like(A)
    for x in range(30):
        for y in range(x+1,30):
            c=int(A[x,y])*((site[y]==i).item()-(site[x]==i).item())
            M[x,y]=c;M[y,x]=-c
    O.append(M%p)
assert np.all(np.sum(O,axis=0)%p==0)
J=sum(q*a for q,a in zip(lam,O))%p
# Solve J times a horizontally joined matrix all at once, independently of the search's explicit inverse.
B=np.column_stack([J]+O)%p
for i in range(30):
    q=np.flatnonzero(B[i:,i]);assert len(q)
    j=i+int(q[-1]);B[[i,j]]=B[[j,i]]
    d=pow(int(B[i,i]),-1,p);B[i]=B[i]*d%p
    v=B[:,i].copy();v[i]=0;B=(B-v[:,None]*B[i])%p
assert np.array_equal(B[:,:30],np.eye(30,dtype=np.int64))
T=[B[:,30+30*j:60+30*j] for j in range(5)]
assert np.array_equal(sum(q*a for q,a in zip(lam,T))%p,np.eye(30,dtype=np.int64))
assert all(np.count_nonzero((J@M-Y)%p)==0 for M,Y in zip(T,O))
words=[];lengths=[]
for i,(parent,gen,unused_pivot_coord) in enumerate(X['word_span_pivots']):
    if not i:
        assert (parent,gen)==(-1,-1)
        M=np.eye(30,dtype=np.int64)
    else:
        assert 0<=parent<i and 0<=gen<5
        M=words[parent]@T[gen]%p
    words.append(M)
    lengths.append(0 if i==0 else lengths[parent]+1)
assert len(words)==900 and max(lengths)==8
# Eliminate from last column instead of the scout's recorded first-pivot order.
wordmat=np.reshape(words,(900,900))
rank,sgn=echelon(wordmat[:,::-1],p);assert rank==900
det=sgn*((-1)**(900*899//2))%p
assert det!=0
detJ=echelon(J,p)[1];assert detJ!=0
best_cut=0
for t in range(1,3):
    for H in combinations(range(5),t):
        L=np.isin(site,H);B=A[np.ix_(L,~L)]
        best_cut=max(best_cut,echelon(B,p)[0]+2)
assert best_cut==14
for k in (2,4,8):
    V=np.zeros((k,k//2),dtype=np.int64)
    for i in range(k//2):V[2*i,i]=1;V[2*i+1,i]=10
    assert np.count_nonzero(V.T@V%p)==0
    assert echelon(V,p)[0]==k//2
    W=np.kron(np.eye(30,dtype=np.int64),V)
    assert echelon(W,p)[0]==15*k
    for N in O:
        assert np.count_nonzero(W.T@np.kron(N,np.eye(k,dtype=np.int64))@W%p)==0
    assert echelon(np.kron(J,np.eye(k,dtype=np.int64)),p)[0]==30*k
r={'status':'PASS','source':sha,'five_binary_location_ranks':[6]*5,'binary_gram_rank':6,
   'physical_pair_binary_ranks':[6]*10,'J_det_mod101':detJ,'word_basis_det_mod101':det,
   'word_basis_rank':rank,'maximum_word_length':max(lengths),'best_physical_cut_mod101':best_cut,
   'certified_even_multiplicity_fixtures':[2,4,8],'inflated_form_restriction_checks':15}
print(json.dumps(r,indent=2))
(P/'verified_result.json').write_text(json.dumps(r,indent=2)+'\n')

