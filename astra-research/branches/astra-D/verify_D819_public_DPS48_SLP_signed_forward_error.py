#!/usr/bin/env python3
"""Parse the public SLP as inert arithmetic, verify exact maps and every path bound."""
import ast, collections
from verify_D818_DPS48_signed_forward_error import *

def parse(p,n,r):
    zero=(Q(0),)*n
    choices={}
    for i in range(n):
       row=tuple(Q(i==j)for j in range(n))
       choices['i'+str(i)]=(row,row,0)
    counts=collections.Counter()
    def leaf(x):
       if isinstance(x,ast.Name):return choices[x.id]
       if isinstance(x,ast.UnaryOp):
          H,A,d=leaf(x.operand)
          if isinstance(x.op,ast.USub):counts['exact_sign']+=1;return tuple(-a for a in H),A,d
          assert isinstance(x.op,ast.UAdd);return H,A,d
       assert isinstance(x,ast.BinOp)
       if isinstance(x.op,(ast.Add,ast.Sub)):
          A,U,m=leaf(x.left);B,V,n0=leaf(x.right);sig=1 if isinstance(x.op,ast.Add)else -1
          counts['add_sub']+=1
          return tuple(a+sig*b for a,b in zip(A,B)),tuple(u+v for u,v in zip(U,V)),1+max(m,n0)
       assert isinstance(x.op,(ast.Mult,ast.Div)) and isinstance(x.right,ast.Constant) and type(x.right.value)==int
       s=Q(x.right.value) if isinstance(x.op,ast.Mult) else Q(1,x.right.value)
       assert s and abs(s.numerator).bit_count()==1 and s.denominator.bit_count()==1
       counts['dyadic_scale']+=1
       A,U,d=leaf(x.left);return tuple(s*a for a in A),tuple(abs(s)*u for u in U),d
    for line in p.read_text().splitlines():
       assert line.endswith(';') and ':=' in line
       lhs,rhs=line[:-1].split(':=',1)
       assert lhs and lhs[0] in 'oyxz' and lhs[1:].isdigit() and lhs not in choices
       z=ast.parse(rhs,mode='eval').body
       choices[lhs]=leaf(z)
    vec=[choices['o'+str(i)]for i in range(r)]
    return [v[0]for v in vec],[v[1]for v in vec],[v[2]for v in vec],dict(counts)
def main():
 T=load()
 S=[];HP=[];H=[]
 for tag,n,r in [('L',16,48),('R',16,48),('P',48,16)]:
    A,B,d,c=parse(Path(f'D818-public-accurate48-{tag}.slp'),n,r)
    expected=sms(Path(f'd801-dps-public-4x4x4-accurate_{tag}.sms'))
    assert [list(x)for x in A]==expected
    S.append(dict(tag=tag,depth=max(d),counts=c,num_input=n,num_output=r,
                  strict_path_envelopes=sum(abs(x)<y for u,v in zip(A,B)for x,y in zip(u,v))))
    HP.append(B if tag!='P' else list(zip(*B)))
 depth=sum(x['depth']for x in S)
 ab=absolute(list(zip(*HP)))
 # Strength from the same signed Gram, without any dependence on the SLP path envelope.
 signed=json.loads(Path('verify-D818-dps48-signed-forward-error.json').read_text())
 pref=[]
 for u in [Q(1,1024),Q(1,256),Q(1,16)]:
    eta=(1+u)**depth-1
    for name,g,bound in zip(('Frobenius','max-entry'),(Q(signed['Frobenius_signed_base'])**2,Q(signed['max_entry_signed_base'])**2),map(Q,ab)):
       f=g+eta*bound
       b=Q(ub(float(f)**.5))
       phi=int(1+(eta/u)*bound/(g-1))+1
       assert f<b*b and 1+(eta/u)*bound/(g-1)<phi
       pref.append(dict(u=str(u),mode=name,base=str(b),prefactor=phi))
 o=dict(terms=48,Brent=4096,full_exact_matching_entries=3*48*16,
        public_commit='8d3f4339cd01c78fb1e939777453395b7c935281',
        shapes_and_path_counts=S,depth_sum=depth,absolute_upper=ab,finite_exact_certificates=pref)
 Path('verify-D819-public-DPS48-SLP-signed-forward-error.json').write_text(json.dumps(o,indent=2)+'\n')
 print(json.dumps(o))
if __name__=='__main__':main()
