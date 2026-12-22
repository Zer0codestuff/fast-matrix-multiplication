#!/usr/bin/env python3
"""Materialize published controls and ordinary products of verified D1069 slots."""
from pathlib import Path
import gzip,json,hashlib,subprocess,sys
import numpy as np
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent/'integral-rectangular'))
from core import load,parse,valid,expanded,sh,SH,CAT
from compare import prior
from witness import matrix_rows
PUB=H.parents[3]/'.local/ref/FastMatrixMultiplication/schemes/results'
PATHS={
 5:'naive_addition_reduced_ZT/5x5x5_m93_c843_ZT.json',
 6:'naive_addition_reduced_ZT/6x6x6_m153_c2171_ZT.json',
 12:'ZT/12x12x12_m1068_ZT.json',
 16:'ZT/16x16x16_m2401_ZT.json'}
RANKS={3:23,4:49,5:93,6:153,12:1068,16:2401}
CITE={2:'known/section2/2x2x2-r7-perminov_cr15_cn24_ZT_reduced-e498eb7.json',3:'known/section3/3x3x3-r23-laderman_1976-b173cf2.json',4:'known/section4/4x4x4-r49-perminov_cr159_fv100_cn474_ZT_reduced-2c050f4.json'}
def source(n,data):
 if n in PATHS:
    p=PUB/PATHS[n];x=json.loads(p.read_bytes());assert x['m']==RANKS[n] and x['n']==[n]*3 and not x['z2']
    assert all(type(u) is int for k in 'uvw' for v in x[k] for u in v)
    F=np.array([x[k]for k in 'uvw'],dtype=np.int64).reshape(3,x['m'],n,n)
    A=[F[0],F[1],F[2].transpose(0,2,1)]
    msg=dict(author_file=PATHS[n],sha256=sh(p))
 else:
    x=next(x for x in data if x['file']==CITE[n]);A=parse(x);msg=dict(catalogue_file=x['file'],catalogue_sha256=sh(CAT))
 if n<=6:assert valid(A,(n,)*3)==n**6
 return A,msg

def kron(A,B):
 C=[]
 for a,b in zip(A,B,strict=True):
    m,n=a.shape[1:];p,q=b.shape[1:]
    C.append(np.einsum('tij,ukl->tuikjl',a,b).reshape(len(a)*len(b),m*p,n*q))
 return C

def subprocess_check(f,size,r):
 msg=[f'{size} {r}']
 for legs in zip(*f,strict=True):
    for x in legs:
      assert x and all(type(i) is int and type(c) is int for i,c in x)
      msg.append(str(len(x))+' '+' '.join(str(i)+' '+str(c)for i,c in x))
 c=subprocess.run([str(H/'check.run')],input='\n'.join(msg)+'\n',text=True,check=True,capture_output=True)
 d,R,n,v,budget,e,ram=map(int,c.stdout.split());assert d==size and R==r and e==0 and n==size**6
 return dict(size=d,products=R,coefficients=n,nonzero_updates=v,proved_abs_bound=budget,mismatches=e,checker_largest_accumulator_bytes=ram)

def output(A,d,kind,pin):
 r=len(A[0])
 F=matrix_rows(A);oc=subprocess_check(F,d,r)
 z=dict(shape=[d,d,d],products=r,factors=F,details=pin,check=oc)
 p=H/f'{kind}-{d}-rank{r}.json.gz'
 p.write_bytes(gzip.compress((json.dumps(z,separators=(',',':'))+'\n').encode(),mtime=0))
 oc.update(artifact=p.name,sha256=sh(p),details=pin)
 print(oc,flush=True)
 return oc

def main():
 data=load();caps=[24,28,32,36];out=[];sizes=list(map(int,sys.argv[1:]))or [12,16,20,24]
 for d in sizes:
    n=d//4;A,p=source(n,data)
    x=output(expanded((n,)*3,A),d,'d1069',dict(outer_sha256=SH,inner=p))
    if d in (12,16):
        B,q=source(d,data)
    elif d==20:
        from pan_control import build_control
        B,q=build_control(data)
    else:
        Z,j=source(2,data);G,k=source(12,data);B=kron(Z,G);q=dict(outer=j,inner=k,recipe='integer Kronecker')
    y=output(B,d,'control',q)
    out.append(dict(size=d,d1069=x,control=y))
 file=H/('replay-'+('-'.join(map(str,sizes)))+'.json');file.write_text(json.dumps(out,indent=2)+'\n')
 print(file,sh(file),flush=True)
if __name__=='__main__':main()
