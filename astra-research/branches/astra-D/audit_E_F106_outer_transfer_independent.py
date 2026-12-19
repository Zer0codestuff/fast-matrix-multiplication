"""Small independent exact replay of E's F106 outer transfer, no large flat scan."""
from pathlib import Path
import itertools,json,re
from fractions import Fraction as Q
D=Path('../astra-E')
F=json.loads((D/'92x94x78_m258656_Q_F106-exceptional-group-transfer-certificate.json').read_bytes())
pub=json.loads(Path('../../../.local/ref/renew/solven.json').read_bytes())
s=next(x for x in pub['schemes']if x['file']==F['source'])
def linear(text,pat,width,idx):
    text=text.replace(' ','')
    if not text.startswith(('+','-')):text='+'+text
    Z=[Q(0)]*width
    for term in re.findall(r'[+-][^+-]+',text):
      x=re.fullmatch(r'([+-])(?:(\d+(?:/\d+)?)\*?)?('+pat+')',term)
      assert x,(text,term)
      q=Q(x[2]or'1')*(-1 if x[1]=='-'else 1)
      Z[idx(x[3])]+=q
    return Z
T=[]
for k,a in enumerate(s['multiplications'],1):
    m=re.fullmatch(r'm(\d+)\s*=\s*\(([^()]*)\)\s*\*\s*\(([^()]*)\)',a)
    assert m and int(m[1])==k,a
    A=linear(m[2],r'a[12][12]',4,lambda z:2*(int(z[1])-1)+int(z[2])-1)
    B=linear(m[3],r'b[12][1-7]',14,lambda z:7*(int(z[1])-1)+int(z[2])-1)
    T.append((A,B,[Q(0)]*14))
for c in s['elements']:
    m=re.fullmatch(r'c([12])([1-7])\s*=\s*(.*)',c)
    assert m
    w=linear(m[3],r'm[1-9][0-9]*',25,lambda z:int(z[1:])-1)
    for k,q in enumerate(w):T[k][2][2*(int(m[2])-1)+int(m[1])-1]=q
assert len(T)==25
X={(i*2+j,j*7+k,k*2+i)for i in range(2)for j in range(2)for k in range(7)}
assert all(sum(A[i]*B[j]*C[k] for A,B,C in T)==((i,j,k)in X) for i,j,k in itertools.product(range(4),range(14),range(14)))
H=[i for i,n in enumerate(F['outer_widths'][2])if n>min(F['outer_widths'][2])]
assert H==[0,1,5]
I=[a*7+h for a in range(2)for h in H];J=[h*2+b for h in H for b in range(2)]
def flat(X):return [Q(x)for l in X for x in l]
def dy(u,v):return [a*b for a in u for b in v]
def add(x,y,z=1):return [a+z*b for a,b in zip(x,y)]
def rank(z,n):
 M=[list(z[n*i:n*(i+1)])for i in range(len(z)//n)];r=0
 for j in range(n):
    k=next((k for k in range(r,len(M))if M[k][j]),None)
    if k is None:continue
    M[r],M[k]=M[k],M[r];a=M[r][j];M[r]=[b/a for b in M[r]]
    for k in range(r+1,len(M)):
      if M[k][j]:M[k]=add(M[k],M[r],-M[k][j])
    r+=1
 return r
assert sorted(t for g in F['group_instructions']for t in g['original_terms'])==list(range(25))
before=[];after=[];OLD=[Q(0)]*144;NEW=[Q(0)]*144
for G in F['group_instructions']:
    u=None;M=[Q(0)]*36;N=[Q(0)]*36
    for k in G['original_terms']:
      A,B,C=T[k];s0=next(x for x in A if x);v=[x/s0 for x in A]
      if u is None:u=v
      assert u==v
      M=add(M,dy([B[j]for j in I],[C[k]for k in J]),s0)
    assert M==flat(G['old_high'])
    for B,C in G['factored_pairs']:
      b=flat(B);c=flat(C)
      assert all(x==0 for k,x in enumerate(b)if k not in I)
      assert all(x==0 for k,x in enumerate(c)if k not in J)
      N=add(N,dy([b[j]for j in I],[c[k]for k in J]))
    assert N==flat(G['new_high'])
    before.append(rank(M,6));after.append(rank(N,6))
    OLD=add(OLD,dy(u,M));NEW=add(NEW,dy(u,N))
assert OLD==NEW
assert before==F['profiles']['before'] and after==F['profiles']['after']
active=sum(G['active']for G in F['group_instructions'])
assert active==F['rank']==258656==3*32612+4*40205
out={'shape':F['shape'],'rank':active,'outer_verified_coefficients':4*14*14,'high_transfer_equalities':len(OLD),'before':before,'after':after,'active_formula':'3*32612 + 4*40205','independent_base_parser':'rational linear syntax; no sibling routines imported','did_not_repeat_leaf_or_flat_scans':True}
Path('audit_E_F106_outer_transfer_independent_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
