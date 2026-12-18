"""Independently replay B's forward DAGs and count physical adjoints by reverse fan-out."""
from verify_tensor import read
from pathlib import Path
import argparse,collections,json

def transpose(G,n):
    H=[{} for _ in range(n)]
    for i,d in enumerate(G):
        for j,c in d.items():H[j][i]=c
    return H

def lin(nodes,expr):
    c=collections.defaultdict(int)
    for i,v in expr:
        for j,z in nodes[i].items():c[j]+=v*z
    return {i:x for i,x in c.items() if x}

def circuit(M,c,desired_adj,nvars):
    # All internal nodes are explicit free signed wires, scalar nodes, or binary additions.
    N=c['source_inputs'];reverse=c['orientation']=='transpose'
    if reverse:M=transpose(M,nvars)
    assert len(M)==c['source_outputs']
    sym=[{i:1} for i in range(N)]
    preds=[[] for i in range(N)]
    kind=['input']*N
    labels=list(range(N))
    lookup={}
    def new(edges,k):
        assert all(0<=i<len(sym) for i,x in edges)
        sym.append(lin(sym,edges));preds.append([i for i,x in edges]);kind.append(k)
        return len(sym)-1
    def synth(terms):
        S=[]
        for i,k in terms:
            assert type(k) is int and k and 0<=i<len(labels)
            j=labels[i];a=abs(k)
            if a!=1:
                if (j,a) not in lookup:lookup[j,a]=new([(j,a)],'mul')
                j=lookup[j,a]
            S.append((j,1 if k>0 else -1))
        assert S
        i,d=S[0]
        for j,sgn in S[1:]:
            i=new([(i,d),(j,sgn)],'add');d=1
        return i,d
    for i,j,x,y in c['helpers']:
        k,s=synth([(i,x),(j,y)]);assert s==1;labels.append(k)
    final=[synth(x) for x in c['final_rows']]
    Y=[(final[j][0],final[j][1]*s) for j,s in c['aliases']]
    assert all(s in (-1,1) and {i:s*z for i,z in sym[j].items()}==q for (j,s),q in zip(Y,M,strict=True))
    out=[j for j,s in Y]; active=set(out);use=collections.Counter(out)
    for j in range(len(sym)-1,-1,-1):
        if j in active:
            for i in preds[j]:use[i]+=1;active.add(i)
    need_adj=desired_adj!=reverse
    fd_add=sum(kind[j]=='add' for j in active);mul=sum(kind[j]=='mul' for j in active)
    adds=sum(use[j]-1 for j in active) if need_adj else fd_add
    computable_adds=sum(k=='add' for k in kind)
    computable_mul=sum(k=='mul' for k in kind)
    claimed_delta=len(M)-N
    assert computable_adds==c['additions'] and computable_mul==c['scalars']
    assert adds<=c['circuit_additions'] and mul<=c['scalars']
    if all(i in active for i in range(N)):
        assert sum(use[j]-1 for j in active)==fd_add+claimed_delta
    return dict(shape=[N,len(M)],requested_adjoint=desired_adj,transposed_certificate=reverse,
                independent_actual_adds=adds,independent_actual_scalar_nodes=mul,
                claimed_circuit_adds=c['circuit_additions'],claimed_scalar_nodes=c['scalars'],
                active_nodes=len(active),all_input_nodes_active=all(i in active for i in range(N)))

def verify(file,baseroot):
    J=json.loads(Path(file).read_text());source=baseroot/J['scheme'];d,terms,r,l,h=read(source)
    m,n,p=d
    z=[list(map(dict,t)) for t in zip(*(row[1:] for row in terms))]
    nc=[m*n,n*p,p*m]
    assert len(terms)==J['rank']
    q=[circuit(M,sl,k==2,N) for k,(M,sl,N) in enumerate(zip(z,J['circuits'],nc,strict=True))]
    weights=sum(abs(x)!=1 for x,*_ in terms)
    assert weights==J['weight_scalings']
    A=sum(v['claimed_circuit_adds'] for v in q)
    S=weights+sum(v['claimed_scalar_nodes'] for v in q)
    assert (A,S,A+S)==tuple(J['certified_ops'][y] for y in ('additions','scalars','total_linear'))
    return dict(source_hash=h,scheme=J['scheme'],cert=Path(file).name,rank=len(terms),columns=q,
         additions=A,scalars_including_product_weight_nodes=S,total_linear=A+S,independent_form_rows_verified=3*len(terms))

def main():
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('paths',nargs='+');a.add_argument('--out')
    arg=a.parse_args();rows=[verify(p,Path('../../../schemes')) for p in arg.paths]
    if arg.out:
        with Path(arg.out).open('x') as q:json.dump(rows,q,indent=2);q.write('\n')
    print(json.dumps(rows,indent=2))
if __name__=='__main__':main()
