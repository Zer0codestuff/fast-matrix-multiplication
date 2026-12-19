"""Brute exact maximum of the leaf multiplier-only response for two stationary levels."""
from signed import *
def max_one(AA,BB):
    def arrays(C):
        K=sorted({i for c in C for i,x in sparse(c)})
        return [[abs(sum(s*c[i] for s,i in zip(a,K))) for c in C] for a in itertools.product([-1,1],repeat=len(K))]
    U,V=arrays(AA),arrays(BB);return max(sum(a*b for a,b in zip(u,v)) for u in U for v in V)
def main():
    (U,V,W),_=strassen()
    base=[[r for r in range(7) if W[r][i]] for i in range(4)]
    one=[max_one([U[r] for r in z],[V[r] for r in z]) for z in base]
    def kron(a,b):return [x*y for x in a for y in b]
    two=[]
    for z in base:
        row=[]
        for t in base:
            row.append(max_one([kron(U[r],U[s]) for r in z for s in t],[kron(V[r],V[s]) for r in z for s in t]))
        two.append(row)
    result={'one_level':one,'two_levels':two}
    f=P/'strassen_sharp.json'
    if '--verify' in sys.argv:assert json.loads(f.read_text())==result
    else:f.write_text(json.dumps(result,indent=2)+'\n')
    print(result)
if __name__=='__main__':main()
