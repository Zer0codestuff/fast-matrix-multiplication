from pathlib import Path
import sys
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'astra-D'))
import audit_E35_closure_independent as D
D.N=64;D.seed_tables(True)
for d in range(4,36):
 m=2*d
 D.A.put('E35-strong',(m,m+1,m+1),D.ro(d)-2*d*(d+1)-4*d-1)
 D.A.put('E35-strong',(m,m,m+1),D.ro(d)-4*d*(d+1)-6*d-2)
 for k in range(1,d-3):
    R=D.ro(d)-4*d*(d+1)-6*d-2-k*(6*d+3)-2*k*(k-1)-k*(k-1)*(k-2)//3-(k-1)
    D.A.put('B+D-E38-combined',(m-k,m,m+1),R)
A=D.run()
for d in (16,20,23,26,29,30,31):
 m=2*d
 print(d,[(k,A[(m-k,m-k,m+1)]) for k in (1,2,3,4,5,6,8)],flush=True)
