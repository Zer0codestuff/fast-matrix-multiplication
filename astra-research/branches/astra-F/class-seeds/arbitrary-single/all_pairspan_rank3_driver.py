#!/usr/bin/env python3
"""Complete rank-three census for the native pair spans of the five binary rank47 seeds."""
from split_incident_flip import *
from subprocess import run
from pathlib import Path
from collections import Counter
if __name__=='__main__':
    A=[]
    for n in sys.argv[1:] or ('AT47','KM47','C3','C4','C5'):
        S=read(n)
        for m in range(3):
            a,b=(m+1)%3,(m+2)%3
            L=' '.join(str(t[a]) for t in S)+' 0\n'+' '.join(str(t[b]) for t in S)+' 0\n'
            p=run([str(H/'all_pairspan_rank3.run'),'100000000'],input=L,capture_output=True,check=True,text=True)
            data=p.stdout.splitlines();j=data[1].split()
            T=[tuple(map(int,l.split())) for l in data[2:]]
            D=[sum(t[b]<<(16*i) for i in bits(t[a])) for t in S]
            rank2=Counter();rank3=Counter()
            for u,r in T:
                z=xor_words(D[i] for i in bits(u));v=[(z>>(16*i))&65535 for i in range(16)]
                assert r==len(system_cols(v))
                if r==2:rank2[min(u.bit_count(),48-u.bit_count())]+=1
                if r==3:rank3[min(u.bit_count(),48-u.bit_count())]+=1
            ok=int(j[2])<int(j[4]);out={'name':n,'mode':m,'complete':ok,'summary':data[:2],'rank2_weight':rank2,'rank3_weight':rank3,'masks':T}
            A.append(out)
            print(n,m,ok,data[1],dict(rank2),dict(rank3),flush=True)
            (H/'all_15_pairspan_rank3.json').write_text(json.dumps(A,separators=(',',':'))+'\n')
