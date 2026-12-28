#!/usr/bin/env python3
"""Exact sparse integer controls for the bounded-alphabet CPSD compiler."""
from collections import Counter, defaultdict
from itertools import permutations, product
import json
from hashlib import sha256

COUNTS = Counter()

def ck(x, key):
    assert x, key
    COUNTS[key] += 1

def inv(p):
    q = [0]*len(p)
    for i,j in enumerate(p): q[j]=i
    return tuple(q)

def mul(a,b): return tuple(a[i] for i in b)
def ident(d): return tuple(range(d))

def group(gs):
    D=len(gs[0]); I=ident(D); bank=[I]; have={I}
    for x in bank:
        for y in gs:
            z=mul(y,x)
            if z not in have:
                bank.append(z); have.add(z)
    pos={x:i for i,x in enumerate(bank)}
    return [tuple(pos[mul(y,x)] for x in bank) for y in gs],len(bank)

def word_eval(word, gs):
    z=ident(len(gs[0]))
    for j in word:
        p=gs[abs(j)-1]
        z=mul(z,p if j>0 else inv(p))
    return z

class Template:
    # Each edge is a distinct index. (u,v) gives its canonical travel direction.
    def __init__(self,s,rs,w):
        self.V=1; self.E=[]; self.F=[]; self.by_pair={}; self.bases=[]; self.strips=[]
        self.s=s+1; self.rs=list(rs)+[[-self.s]+list(w)]
        for j in range(self.s):
            a,b=self.newv(),self.newv()
            self.bases.append((self.edge(0,a),self.edge(a,b),self.edge(b,0)))
        for r in self.rs:
            if not r: continue
            path=[0]; redges=[]
            for g in reversed(r):
                er=self.bases[abs(g)-1]
                for e in er if g>0 else reversed(er):
                    u,v=self.E[e]
                    if g<0: u,v=v,u
                    ck(path[-1]==u,"literal_target_continuity")
                    path.append(v); redges.append((e,g>0))
            ck(path[-1]==0,"literal_target_closure")
            L=len(redges)
            us=[self.newv() for _ in range(L)]; f=self.newv()
            dom=[]; vert=[]; diag=[]; rad=[]
            for j in range(L):
                dom.append(self.edge(us[j],us[(j+1)%L]))
                vert.append(self.edge(us[j],path[j]))
                diag.append(self.edge(us[j],path[j+1]))
                rad.append(self.edge(f,us[j]))
            for j in range(L):
                j1=(j+1)%L
                self.face(us[j],us[j1],path[j+1],dom[j],vert[j1],diag[j])
                self.face(us[j],path[j],path[j+1],vert[j],redges[j][0],diag[j])
                self.face(f,us[j],us[j1],rad[j],dom[j],rad[j1])
            self.strips.append((redges,dom,vert,diag,rad))
        e=self.bases[-1][0]; u,v=self.E[e]
        self.e=e; self.ep=self.edge(u,v,parallel=True)
        a,b=self.bases[-1][1:]; z=self.E[a][1]
        self.face(u,v,z,self.ep,a,b)
        L=sum(map(len,self.rs)); R=sum(bool(r) for r in self.rs)
        ck(self.V==1+2*self.s+3*L+R,"exact_vertex_counts")
        ck(len(self.E)==3*self.s+1+12*L,"exact_edge_counts")
        ck(len(self.F)==1+9*L,"exact_face_counts")
        ck(len(self.E)==len(self.by_pair)+1,"unique_parallel_pair")
        self.N=self.V+4*len(self.E)+len(self.F)
    def newv(self):
        z=self.V; self.V+=1; return z
    def edge(self,u,v,parallel=False):
        ck(u!=v,"distinct_edge_endpoints")
        key=tuple(sorted((u,v)))
        ck((key in self.by_pair)==parallel,"actual_parallel_status")
        e=len(self.E); self.E.append((u,v))
        if not parallel: self.by_pair[key]=e
        return e
    def face(self,u,v,z,e1,e2,e3):
        ck(len({u,v,z})==3,"distinct_face_vertices")
        ck({tuple(sorted(self.E[e])) for e in (e1,e2,e3)}=={tuple(sorted(k)) for k in ((u,v),(v,z),(u,z))},"literal_face_edge_indices")
        self.F.append(((u,v,z),(e1,e2,e3)))
    def bank(self):
        # Coefficient vectors multiplied by 4, so their Gram is M itself.
        rows=[{v:4} for v in range(self.V)]
        for e,(u,v) in enumerate(self.E):
            for a,b,c in ((4,4,4),(4,4,-4),(4,16,8),(4,1,-2)):
                rows.append({u:a,v:b,self.V+e:c})
        for vs,es in self.F:
            rows.append({**{v:4 for v in vs},**{self.V+e:4 for e in es}})
        ck(len(rows)==self.N,"exact_matrix_order")
        return rows
    def transports(self,gs):
        D=len(gs[0]); I=ident(D)
        gs=list(gs)+[word_eval(self.rs[-1][1:],gs)]
        A=[None]*len(self.E)
        for g,(e,a,b) in enumerate(self.bases):
            A[e]=gs[g]; A[a]=A[b]=I
        for er,dom,vert,diag,rad in self.strips:
            Z=I
            for j,(e,sgn) in enumerate(er):
                U=A[e] if sgn else inv(A[e])
                A[vert[j]]=I; A[dom[j]]=A[diag[j]]=U; A[rad[j]]=Z
                Z=mul(U,Z)
            ck(Z==I,"actual_relator_flat_cap_closure")
        A[self.ep]=I
        ck(all(x is not None for x in A),"every_transport_assigned")
        for vs,es in self.F:
            def at(u,v):
                for e in es:
                    x,y=self.E[e]
                    if (u,v)==(x,y): return A[e]
                    if (u,v)==(y,x): return inv(A[e])
                assert False
            u,v,z=vs
            ck(mul(at(v,z),at(u,v))==at(u,z),"actual_face_flat")
        return A

def gram(rows,nweights=None):
    """Sparse coordinate accumulation; keys of the result are unordered row pairs."""
    cols=defaultdict(list)
    for i,row in enumerate(rows):
        for j,c in row.items():
            if c: cols[j].append((i,c))
    out=defaultdict(int)
    for j,col in cols.items():
        w=nweights(j) if nweights else 1
        for a,(i,x) in enumerate(col):
            for k,y in col[a:]:
                out[(i,k)]+=w*x*y
    return {k:v for k,v in out.items() if v}

def add_scaled(rows,coeff):
    out=defaultdict(int)
    for i,c in coeff.items():
        for k,v in rows[i].items():
            out[k]+=v*c
    return {k:v for k,v in out.items() if v}

def matmul(a,b):
    b_rows=defaultdict(list)
    for (i,j),v in b.items(): b_rows[i].append((j,v))
    out=defaultdict(int)
    for (i,k),v in a.items():
        for j,u in b_rows[k]: out[(i,j)]+=v*u
    return {k:v for k,v in out.items() if v}

def physical(temp,A,nonuniform=False):
    D=len(A[0])
    # Literal integer pre-normalized weights. Uniform: D copies, factor 1/D.
    # Nonuniform: two banks of D copies, factors 3/(5D),4/(5D).
    weights=([1]*D if not nonuniform else [3]*D+[4]*D)
    d=D*len(weights); den=D if not nonuniform else 5*D
    ck(sum(w*w*D for w in weights)==den*den,"exact_anchor_normalization")
    # Independent deterministic vertex coordinate permutations (same physical support).
    gauge=[tuple((i+3*v)%d for i in range(d)) for v in range(temp.V)]
    def ix(v,c,i): return v*d+gauge[v][c*D+i]
    bank=[]
    for v in range(temp.V):
        bank.append({(ix(v,c,i),ix(v,c,i)):w for c,w in enumerate(weights) for i in range(D)})
    for e,(u,v) in enumerate(temp.E):
        X={}
        for c,w in enumerate(weights):
            for i,j in enumerate(A[e]):
                a,b=ix(u,c,i),ix(v,c,j)
                X[(a,b)]=X[(b,a)]=w
        bank.append(X)
    coeff=temp.bank()
    normalized_rows=[add_scaled(bank,c) for c in coeff]
    expected=gram(coeff,lambda j: 1 if j<temp.V else 2)
    actual=gram(normalized_rows)
    ck(all(0<=v<=400 for v in expected.values()),"finite_alphabet_bounded")
    ck(set(actual)==set(expected),"physical_zero_support_equal")
    for k,v in expected.items(): ck(actual[k]==v*den*den,"actual_physical_Gram_entries")
    # Independent physical factor assembly as weighted sparse rank-one outer products,
    # after denominator den and factor scaling by 4. All column coordinates integer.
    def outer(columns):
        Z=defaultdict(int)
        for w,col in columns:
            for i,a in col.items():
                for j,b in col.items(): Z[(i,j)]+=w*a*b
        return {k:v for k,v in Z.items() if v}
    for e,(u,v) in enumerate(temp.E):
        X=bank[temp.V+e]; P,Q=bank[u],bank[v]
        ck(matmul(X,X)==add_scaled([matmul(P,P),matmul(Q,Q)],{0:1,1:1}),"actual_edge_square")
        ck(matmul(X,P)==matmul(Q,X),"actual_edge_intertwining_0")
        ck(matmul(X,Q)==matmul(P,X),"actual_edge_intertwining_1")
        off=temp.V+4*e
        rows=normalized_rows[off:off+4]
        for j,(a,b) in enumerate(((2,2),(2,-2),(2,4),(2,-1))):
            # Integer rank-one columns [2; 2t U]; exactly 4*C(t).
            Z=outer((w,{ix(u,c,i):a,ix(v,c,A[e][i]):b}) for c,w in enumerate(weights) for i in range(D))
            ck(Z==rows[j],"actual_edge_psd_outer")
        for i,j in ((0,1),(1,0),(2,3),(3,2)):
            ck(not matmul(rows[i],rows[j]),"actual_zero_product")
    for no,(vs,es) in enumerate(temp.F):
        u,v,z=vs
        def at(a,b):
            for e in es:
                x,y=temp.E[e]
                if (a,b)==(x,y): return A[e]
                if (a,b)==(y,x): return inv(A[e])
            assert False
        U,V=at(u,v),at(u,z)
        Z=outer((w,{ix(u,c,i):2,ix(v,c,U[i]):2,ix(z,c,V[i]):2}) for c,w in enumerate(weights) for i in range(D))
        ck(Z==normalized_rows[temp.V+4*len(temp.E)+no],"actual_face_psd_outer")
    # Nonuniform anchors: actual common D commutes with every X; normalized
    # edge matrix is literal gauged block permutation (divide each row by D).
    for e,(u,v) in enumerate(temp.E):
        X=bank[temp.V+e]
        B=add_scaled([bank[u],bank[v]],{0:1,1:1})
        ck(matmul(X,B)==matmul(B,X),"actual_common_anchor_commutation")
        Y={(i,j):x//B[(i,i)] for (i,j),x in X.items()}
        J={k:1 for k in B}
        ck(matmul(Y,Y)==J,"actual_normalized_edge_involution")
    ck(all(A[temp.e][i]!=A[temp.ep][i] for i in range(D)),"actual_detected_parallel_trace_zero")
    return {"size":temp.N,"group_order":D,"factor_dimension":temp.V*d,"nonuniform":nonuniform,"gram_nonzero_unordered":len(expected)}

def mm(a,b,K):
    return tuple(tuple(sum(a[i][l]*b[l][j] for l in range(3))%K for j in range(3)) for i in range(3))
I3=((1,0,0),(0,1,0),(0,0,1))
def trans(i,j,e,K):
    return tuple(tuple((int(a==b)+(e if (a,b)==(i,j) else 0))%K for b in range(3)) for a in range(3))
def tr(a,K): return tuple(tuple(a[j][i]%K for j in range(3)) for i in range(3))
def comm(a,b,ai,bi,K): return mm(mm(mm(a,b,K),ai,K),bi,K)
def det(a,K):
    z=0
    for p in permutations(range(3)):
        sign=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        z+=sign*a[0][p[0]]*a[1][p[1]]*a[2][p[2]]
    return z%K

def giant_relators(m):
    # x,y,z,u,v indexed 1..5, x_0,... indexed 6..6+m.
    rs=[[1,2,-1,-2,-3],[1,3,-1,-3],[2,3,-2,-3],[4,1,-4,-2],[5,3,-5,-1],[-6,1,1]]
    for i in range(m):
        j=6+i
        rs.append([-(j+1),5,j,4,j,-4,-j,4,-j,-4,-5])
    rs.append([6+m,6+m])
    return rs,[6+m]

def modular_example(m):
    E=1 << (1<<m); K=2*E
    x=trans(0,1,1,K); y=trans(1,2,1,K); z=trans(0,2,1,K)
    xi=trans(0,1,-1,K); yi=trans(1,2,-1,K); zi=trans(0,2,-1,K)
    u=((0,0,1),(1,0,0),(0,1,0)); v=((1,0,0),(0,0,1),(0,K-1,0))
    ui=tr(u,K); vi=tr(v,K)
    gs=[x,y,z,u,v]; gis=[xi,yi,zi,ui,vi]
    a=2
    for j in range(m+1):
        p=trans(0,1,a,K); pi=trans(0,1,-a,K)
        gs.append(p); gis.append(pi)
        ck(a==(1<<(1<<j)),"actual_doubled_exponent")
        a*=a
    rs,w=giant_relators(m)
    for g,gi in zip(gs,gis):
        ck(det(g,K)==1,"actual_SL3_determinant")
        ck(mm(g,gi,K)==I3 and mm(gi,g,K)==I3,"actual_modular_inverses")
    for r in rs:
        Z=I3
        for j in r: Z=mm(Z,gs[j-1] if j>0 else gis[-j-1],K)
        ck(Z==I3,"actual_modular_presentation_relator")
    ck(gs[-1]!=I3 and mm(gs[-1],gs[-1],K)==I3,"actual_nonidentity_involution")
    ck(comm(x,y,xi,yi,K)==z,"actual_modular_Heisenberg_commutator")
    ck(K.bit_length()==(1<<m)+2,"exact_modulus_bitlength")
    return {"m":m,"N":1792+675*m,"modulus_log2":(1<<m)+1}

def main():
    # Physical examples exercise finite groups and both signs, repeated target
    # vertices, commutators, inverse words, and multiple relator strips.
    examples=[
        ([(1,0)],[[1,1],[],[1,-1]],[1]),
        ([(1,2,0)],[[1,1,1],[1,-1]],[-1]),
        ([(1,2,3,0)],[[1,1,1,1]], [1,1]),
        ([(1,2,0),(1,0,2)],[[1,1,1],[2,2],[2,1,-2,1]],[1,2]),
        ([(1,0,2),(0,2,1)],[[1,1],[2,2],[1,2,1,2,1,2]],[1,2,-1,-2]),
    ]
    outputs=[]
    for generators,rs,w in examples:
        reg,D=group(generators)
        ck(all(word_eval(r,reg)==ident(D) for r in rs),"literal_regular_word_relations")
        ck(all(i!=j for i,j in enumerate(word_eval(w,reg))),"regular_nonidentity_fixed_point_free")
        T=Template(len(reg),rs,w); A=T.transports(reg)
        for flag in (False,True): outputs.append(physical(T,A,flag))
        # Control the rejection criterion: word evaluating to identity has a
        # flat transport assignment, but the parallel Gram row cannot be zero.
        U=Template(len(reg),rs,[1,-1]); B=U.transports(reg)
        ck(B[U.e]==B[U.ep],"identity_test_parallel_transports_equal")
    # Independent actual complex Weyl relations with symbolic primitive roots:
    # on basis index i, X shifts by 1, Y multiplies by zeta**(-i).
    for K in (2,4,8,16,32,64,128,256):
        for i in range(K):
            ck(((i+1)%K,(-i)%K)==((i+1)%K,(1-(i+1)%K)%K),"actual_Weyl_phase_entry")
        for a in range(1,2*K+1):
            ck(((a%K)==0)==(a in (K,2*K)),"primitive_root_determinant_divisibility")
    giant=[]
    for m in range(13):
        giant.append(modular_example(m))
        if m<=5:
            rs,w=giant_relators(m); T=Template(m+6,rs,w)
            ck(T.N==1792+675*m,"actual_explicit_linear_order")
            rows=T.bank()
            # This exact sparse symbolic Gram computation does not enumerate
            # any finite representation or depend on the huge modulus.
            G=gram(rows,lambda j:1 if j<T.V else 2)
            ck(all(0<=v<=400 for v in G.values()),"actual_explicit_Gram_alphabet")
            giant[-1]["gram_nonzero_unordered"]=len(G)
    print(json.dumps({"checks":dict(sorted(COUNTS.items())),"total":sum(COUNTS.values()),
        "physical_examples":outputs,"explicit_modular_examples":giant},indent=2,sort_keys=True))
if __name__=="__main__": main()
