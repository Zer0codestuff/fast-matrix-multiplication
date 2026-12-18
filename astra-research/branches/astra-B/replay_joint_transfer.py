"""Read both pinned sources and replay only the certified local graft recipes."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from pathlib import Path
import gzip,hashlib,json,math,sys
from scheme_source import by_name

def load(p,sha):
 c=hashlib.sha256();V=[[],[],[]];W=[]
 with gzip.open(p,'rb') as f:
    header=f.readline();c.update(header);tag,m,n,p,r=header.split();assert tag==b'FMMQ1'
    for row in f:
        c.update(row);x=list(map(int,row.split()));W.append(F(x[0],x[1]));k=2
        for y in V:
            h=x[k];D={}
            for i,j in zip(x[k+1:k+1+2*h:2],x[k+2:k+1+2*h:2],strict=True):assert i not in D and j;D[i]=j
            k+=2*h+1;y.append(D)
        assert len(row)>0 and k==len(x)
 assert len(W)==int(r) and sha==c.hexdigest();return V,W

def shape(v):
 h=math.gcd(*v.values());h*=1 if v[min(v)]>0 else -1
 return tuple(sorted((i,x//h) for i,x in v.items())),h

def terms(V,W):
 out=Counter()
 for a,b,c,w in zip(*V,W,strict=True):
    p,k=shape(a);q,l=shape(b);r,m=shape(c);out[p,q,r,w*k*l*m]+=1
 return out

if __name__=='__main__':
 J=json.loads(Path(sys.argv[1] if len(sys.argv)>1 else 'B-C-TRANSFER-CERTIFICATES.json').read_text());o=[]
 for name,X in J.items():
    P,row=by_name(name);old,w0=load(P,row['sha256_uncompressed']);new,w1=load(Path('../astra-C')/X['new_source'],X['new_sha256'])
    T0,T1=terms(old,w0),terms(new,w1);assert sum((T0-T1).values())==5 and sum((T1-T0).values())==4 and len(w0)==len(w1)+1
    count=[]
    for t,(U,V,R) in enumerate(zip(old,new,X['recipes'],strict=True)):
        known={shape(x)[0] for x in U};seen_new={};recipes={x['new_index']:x for x in R['novel_recipes']};req=0
        for k,r in enumerate(V):
            v=shape(r)[0]
            if v in known:assert k not in recipes;continue
            row=recipes[k];req+=1;b=defaultdict(F);assert len(row['parents'])==len(row['coeffs'])==2
            for u,ch in zip(row['parents'],row['coeffs'],strict=True):
                k0=U[u] if isinstance(u,int) else seen_new[int(u.split(':')[1])]
                for i,c in k0.items():b[i]+=F(ch)*c
            assert dict(r)=={i:c for i,c in b.items() if c};known.add(v);seen_new[k]=r
        assert req==len(recipes);count.append(req)
    assert count==[2,3,0] and X['linear_overhead']==13 and X['additions_overhead']==4 and X['scaling_overhead']==9
    o.append((name,len(w1)))
 print(len(o),'valid rank-minus-one files with at most +13 linear operations; all source SHA, terms, and recipes checked.')
