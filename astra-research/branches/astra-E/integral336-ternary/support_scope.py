#!/usr/bin/env python3
from biclique_rank import *
def cap(rec,a,p,r):
    q=dict(terminal_rows=[*rec['terminal_rows']],terminal_columns=[*rec['terminal_columns']])
    q['terminal_rows'][a]=[x for x in q['terminal_rows'][a]if sum(bool(z)for z in x)<=p]
    j=(a+1)%3
    q['terminal_columns'][j]=[x for x in q['terminal_columns'][j]if sum(bool(z)for z in x)<=r]
    return q
if __name__=='__main__':
    rec=json.loads((H/'gauge-complete.json').read_text());A=[]
    for a in range(3):
        L=[]
        for p,r in itertools.product(range(1,9),repeat=2):
            Z=cap(rec,a,p,r)
            B,_,_=task(a,Z)
            B.pop('certificate',None)
            B['max_left_support']=p;B['max_right_support']=r
            L.append(B)
        for p in range(1,9):
            V=[q['feasibility']for q in L if q['max_left_support']==p]
            assert all(int(x)<=int(y)for x,y in zip(V,V[1:]))
            print(a,p,''.join(str(int(t))for t in V),flush=True)
        for r in range(1,9):
            V=[q['feasibility']for q in L if q['max_right_support']==r]
            assert all(int(x)<=int(y)for x,y in zip(V,V[1:]))
        A.append(L)
    (H/'support-scope.json').write_text(json.dumps(A,indent=2)+'\n')
