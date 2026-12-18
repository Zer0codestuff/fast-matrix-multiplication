"""Audit the exact support of Mid→Full in the C07 primal packing."""
from pathlib import Path
import json,sys
from balanced_triangular_audit import blk

def expected(a,b,c,t):
    s=a+b-1;return ({0} if a>=2 else set())|set(range(1,min(c,(2*s-1)//t)+1))

def check(a,b,c,t):
    s=a+b-1;F=blk(a,b,c,t);got=set();seen=0
    for ell in range(a):
        A=[int(i==ell) for i in range(a)]
        for h in range(s):
            Q=[0]*((c+1)*b+s);Q[(c+1)*b+h]=1;U=F(A,Q)
            row=[]
            for j in range(c+1):
                if any(U[j*s:(j+1)*s]):row.append(j);got.add(j)
            P=b+ell+h;k=h//t
            want=[j for j in range(c+1) if j<=k and P<s or j>k and P>=max(s,j*t)]
            assert row==want,(a,b,c,t,h,ell,row,want);seen+=c+1
    assert got==expected(a,b,c,t),(a,b,c,t,got,expected(a,b,c,t));return dict(a=a,b=b,c=c,t=t,off_diagonal=sorted(got),checks=seen)

if __name__=='__main__':
    D=[check(a,b,c,t) for a in range(1,5) for b in range(1,5) for c in range(1,6) for t in range((a+2*b-2)//c+1,(a+2*b-2)//c+4)]
    out=dict(cases=len(D),checks=sum(x['checks'] for x in D),complete=sum(x['off_diagonal']==list(range(x['c']+1)) for x in D),example=D[-1]);print(out)
    (Path(__file__).resolve().parent/'C-FMM-32-triangular-support-audit.json').write_text(json.dumps(dict(summary=out,results=D),indent=2)+'\n')
