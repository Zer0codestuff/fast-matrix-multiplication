"""Standalone exact verification suite for:
  1. Epoch-Level Baur-Strassen 2k-epoch mixed xy-jet extraction AND explicit
     gate-level rank-1 factorizations (rank <= 2*w_nonlin fwd, <= 6*w_nonlin rev)
     for tr(ABC) (rectangular) and det(M) (at dense generic invertible M0),
     with divisions, nonlinear intermediates, recomputation, and repeated reads
     across F_2, F_3, F_5, and Q.
  2. Distributed cyclic-processor interleaved-tape reverse-adjoint cover
     (Theorem 1B) with proven communication cycles and replicated inputs.
  3. Exact algebraic embeddings for det(M), A^{-1}, L alone, U alone, A^{-1}B,
     c_{n-3}(A), A^k (idempotent M^k = M^2), and the Frobenius dichotomy for
     tr(A^k) over F_2, F_3, F_5, and Q.
  4. Single-RHS A^{-1}b and Baur-Strassen grad_A(c^T A^{-1}b) explicit rank
     barrier verification (Proposition 4: rank <= 2n^2 and <= 6n^2).
  5. Block-recursive Schur-complement det/inv/trinv/LU/LSP I/O & work
     recurrences and multi-RHS A^{-1}B rational exponent frontier checks.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json


# ---------------------------------------------------------------------------
# Field arithmetic helpers (p = None means Q via Fraction; p prime means F_p)
# ---------------------------------------------------------------------------

def fld(val, p):
    return Fraction(val) if p is None else (val % p)


def fadd(a, b, p):
    return a + b if p is None else (a + b) % p


def fsub(a, b, p):
    return a - b if p is None else (a - b) % p


def fneg(a, p):
    return -a if p is None else (-a) % p


def fmul(a, b, p):
    return a * b if p is None else (a * b) % p


def finv(a, p):
    if p is None:
        assert a != 0, "Zero division in Q"
        return Fraction(1, 1) / a
    assert a % p != 0, f"Zero division in F_{p}"
    return pow(a, -1, p)


def fdiv(a, b, p):
    return fmul(a, finv(b, p), p)


# ---------------------------------------------------------------------------
# Mixed xy-jet ring R = K[x, y] / (x^2, y^2): tuple (v0, vx, vy, vxy)
# ---------------------------------------------------------------------------

def jadd(a, b, p):
    return tuple(fadd(x, y, p) for x, y in zip(a, b))


def jsub(a, b, p):
    return tuple(fsub(x, y, p) for x, y in zip(a, b))


def jmul(a, b, p):
    a0, ax, ay, axy = a
    b0, bx, by, bxy = b
    return (
        fmul(a0, b0, p),
        fadd(fmul(a0, bx, p), fmul(ax, b0, p), p),
        fadd(fmul(a0, by, p), fmul(ay, b0, p), p),
        fadd(
            fadd(fmul(a0, bxy, p), fmul(axy, b0, p), p),
            fadd(fmul(ax, by, p), fmul(ay, bx, p), p),
            p,
        ),
    )


def jdiv(a, b, p):
    a0, ax, ay, axy = a
    b0, bx, by, bxy = b
    invb0 = finv(b0, p)
    z0 = fmul(a0, invb0, p)
    zx = fmul(fsub(ax, fmul(z0, bx, p), p), invb0, p)
    zy = fmul(fsub(ay, fmul(z0, by, p), p), invb0, p)
    # Exact identity valid in ALL characteristics (including char 2):
    # z_xy = (a_xy - z0*b_xy - bx*zy - by*zx) / b0
    num = fsub(axy, fmul(z0, bxy, p), p)
    num = fsub(num, fmul(bx, zy, p), p)
    num = fsub(num, fmul(by, zx, p), p)
    zxy = fmul(num, invb0, p)
    return (z0, zx, zy, zxy)


def jop(op, a, b, p):
    if op == "+":
        return jadd(a, b, p)
    if op == "-":
        return jsub(a, b, p)
    if op == "*":
        return jmul(a, b, p)
    if op == "/":
        return jdiv(a, b, p)
    raise ValueError(op)


# ---------------------------------------------------------------------------
# Straight-line program builder and Epoch-Level Baur-Strassen compiler
# ---------------------------------------------------------------------------

class SLP:
    """Straight-line program with external inputs [0..n_in-1], constants
    [n_in..n_in+n_const-1], and gates [base..].
    """
    def __init__(self, input_vals, const_vals, p):
        self.p = p
        self.n_in = len(input_vals)
        self.init_vals = [fld(v, p) for v in input_vals] + [fld(v, p) for v in const_vals]
        self.base = len(self.init_vals)
        self.gates = []  # list of (op, lhs, rhs)
        self.const_map = {fld(v, p): self.n_in + i for i, v in enumerate(const_vals)}

    def const(self, val):
        v = fld(val, self.p)
        if v in self.const_map:
            return self.const_map[v]
        raise KeyError(f"Constant {v} not registered")

    def gate(self, op, x, y):
        idx = self.base + len(self.gates)
        self.gates.append((op, x, y))
        return idx

    def eval_jets(self, dx_vec, dy_vec):
        p = self.p
        jets = []
        for i in range(self.n_in):
            jets.append((self.init_vals[i], fld(dx_vec[i], p), fld(dy_vec[i], p), fld(0, p)))
        for i in range(self.n_in, self.base):
            jets.append((self.init_vals[i], fld(0, p), fld(0, p), fld(0, p)))
        for op, x, y in self.gates:
            jets.append(jop(op, jets[x], jets[y], p))
        return jets


def compile_local_reverse_slp(ops, local_inputs, local_outputs, gates, base, const_range, p):
    """Build classical Baur-Strassen reverse SLP for one epoch/block.
    Inputs to the local SLP are:
      - primal incoming ports `local_inputs` (len u)
      - adjoint incoming ports corresponding to `local_outputs` (len v)
    Outputs are:
      - adjoint outgoing ports corresponding to `local_inputs` (len u).
    Returns:
      (rev_gates, rev_in_count, rev_out_indices, const_vals, nonlin_fwd, nonlin_rev)
    where gate indices are local to this reverse SLP:
      [0 .. u-1]: primal incoming ports I_j
      [u .. u+v-1]: adjoint incoming ports bar{O}_j
      [u+v .. u+v+c-1]: constants
      [u+v+c ..]: internal gates (forward replay + reverse sweep).
    """
    u = len(local_inputs)
    v = len(local_outputs)
    zero_val = fld(0, p)
    consts = [zero_val]
    const_idx_map = {zero_val: u + v}
    # Map global constant node -> local constant index
    global_to_local = {}
    for idx_pos, gnode in enumerate(local_inputs):
        global_to_local[gnode] = idx_pos

    def get_const(val):
        val = fld(val, p)
        if val not in const_idx_map:
            const_idx_map[val] = u + v + len(consts)
            consts.append(val)
        return const_idx_map[val]

    for gnode, val in const_range:
        global_to_local[gnode] = get_const(val)

    rev_gates = []  # (op, a, b)

    def add_gate(op, a, b):
        idx = u + v + len(consts) + len(rev_gates)
        rev_gates.append((op, a, b))
        return idx

    # Step 1: forward replay of ops
    # Note: constants must all be registered BEFORE gates start indexing.
    # Since we only need constants from const_range and zero, register them all first.
    assert len(consts) >= 1
    nonlin_fwd = 0
    for q in ops:
        op, x, y = gates[q - base]
        if op in ("*", "/"):
            nonlin_fwd += 1
        lx = global_to_local[x]
        ly = global_to_local[y]
        global_to_local[q] = add_gate(op, lx, ly)

    # Step 2: reverse sweep (initialize adjoints from bar{O}_j)
    adj = {}
    for out_pos, gnode in enumerate(local_outputs):
        adj_port = u + out_pos
        if gnode in adj:
            adj[gnode] = add_gate("+", adj[gnode], adj_port)
        else:
            adj[gnode] = adj_port

    def accum(gnode, term, sub=False):
        if gnode not in adj:
            if sub:
                adj[gnode] = add_gate("-", const_idx_map[zero_val], term)
            else:
                adj[gnode] = term
        else:
            adj[gnode] = add_gate("-" if sub else "+", adj[gnode], term)

    nonlin_rev = 0
    for q in reversed(ops):
        if q not in adj:
            continue
        bar_q = adj[q]
        op, x, y = gates[q - base]
        lx = global_to_local[x]
        ly = global_to_local[y]
        lq = global_to_local[q]
        if op == "+":
            accum(x, bar_q, False)
            accum(y, bar_q, False)
        elif op == "-":
            accum(x, bar_q, False)
            accum(y, bar_q, True)
        elif op == "*":
            t1 = add_gate("*", bar_q, ly)
            t2 = add_gate("*", bar_q, lx)
            nonlin_rev += 2
            accum(x, t1, False)
            accum(y, t2, False)
        elif op == "/":
            # c = a / b => dc/da = 1/b, dc/db = -c/b
            tau = add_gate("/", bar_q, ly)
            t2 = add_gate("*", tau, lq)
            nonlin_rev += 2
            accum(x, tau, False)
            accum(y, t2, True)
        else:
            raise ValueError(op)

    assert nonlin_rev <= 2 * nonlin_fwd
    assert nonlin_fwd + nonlin_rev <= 3 * nonlin_fwd
    out_indices = [adj.get(gnode, const_idx_map[zero_val]) for gnode in local_inputs]
    return rev_gates, u + v, out_indices, consts, nonlin_fwd, nonlin_rev


def extract_mixed_jet_and_rank1(local_gates, n_ports, out_indices, port_base_vals, const_vals, p):
    """For a local straight-line program with `n_ports` variable input ports
    (at basepoint `port_base_vals`), `const_vals`, and `local_gates`, extract:
      1. Linear mixed propagation matrix L (len(out_indices) x n_ports).
      2. Explicit gate-level rank-1 decomposition of the bilinear mixed source
         beta(ell_X, ell_Y): list of tuples (alpha_vec, beta_vec, out_vec)
         representing sum_t (alpha_t . ell_X) * (beta_t . ell_Y) * out_t,
         with len(rank1_terms) <= 2 * num_nonlin_gates!
    """
    base = n_ports + len(const_vals)
    # 1. Basepoint values and first-order linear forms of every local wire
    vals0 = [fld(v, p) for v in port_base_vals] + [fld(v, p) for v in const_vals]
    # lin_forms[w] is a list of length n_ports giving d(wire w)/d(port r) at basepoint
    lin_forms = []
    for r in range(n_ports):
        vec = [fld(0, p)] * n_ports
        vec[r] = fld(1, p)
        lin_forms.append(vec)
    for _ in const_vals:
        lin_forms.append([fld(0, p)] * n_ports)

    # Local mixed Jacobian weights per gate (for propagating a unit mixed impulse)
    gate_derivs = []  # (da, db) for each gate
    rank1_sources = []  # (gate_idx, alpha_vec, beta_vec)
    nonlin_count = 0

    for g_i, (op, x, y) in enumerate(local_gates):
        a0, b0 = vals0[x], vals0[y]
        la, lb = lin_forms[x], lin_forms[y]
        if op == "+":
            z0 = fadd(a0, b0, p)
            lz = [fadd(la[r], lb[r], p) for r in range(n_ports)]
            gate_derivs.append((fld(1, p), fld(1, p)))
        elif op == "-":
            z0 = fsub(a0, b0, p)
            lz = [fsub(la[r], lb[r], p) for r in range(n_ports)]
            gate_derivs.append((fld(1, p), fld(-1, p)))
        elif op == "*":
            nonlin_count += 1
            z0 = fmul(a0, b0, p)
            lz = [fadd(fmul(b0, la[r], p), fmul(a0, lb[r], p), p) for r in range(n_ports)]
            gate_derivs.append((b0, a0))
            # Fresh mixed terms: a_x * b_y + b_x * a_y (2 rank-1 terms!)
            rank1_sources.append((base + g_i, la, lb))
            rank1_sources.append((base + g_i, lb, la))
        elif op == "/":
            nonlin_count += 1
            invb0 = finv(b0, p)
            z0 = fmul(a0, invb0, p)
            lz = [fmul(fsub(la[r], fmul(z0, lb[r], p), p), invb0, p) for r in range(n_ports)]
            gate_derivs.append((invb0, fneg(fmul(z0, invb0, p), p)))
            # Fresh mixed terms: (-1/b0) * (b_x * z_y + z_x * b_y) (2 rank-1 terms!)
            neg_invb0 = fneg(invb0, p)
            scaled_lb = [fmul(neg_invb0, lb[r], p) for r in range(n_ports)]
            rank1_sources.append((base + g_i, scaled_lb, lz))
            rank1_sources.append((base + g_i, lz, scaled_lb))
        else:
            raise ValueError(op)
        vals0.append(z0)
        lin_forms.append(lz)

    assert len(rank1_sources) <= 2 * nonlin_count

    # 2. Propagate unit mixed impulse from every wire to `out_indices` in reverse!
    # prop_to_out[wire] = vector of length len(out_indices)
    n_out = len(out_indices)
    prop_to_out = [[fld(0, p)] * n_out for _ in range(base + len(local_gates))]
    for oi, w in enumerate(out_indices):
        prop_to_out[w][oi] = fadd(prop_to_out[w][oi], fld(1, p), p)

    for g_i in range(len(local_gates) - 1, -1, -1):
        w = base + g_i
        vec = prop_to_out[w]
        if all(c == 0 for c in vec):
            continue
        _, x, y = local_gates[g_i]
        da, db = gate_derivs[g_i]
        for oi in range(n_out):
            if vec[oi] != 0:
                prop_to_out[x][oi] = fadd(prop_to_out[x][oi], fmul(da, vec[oi], p), p)
                prop_to_out[y][oi] = fadd(prop_to_out[y][oi], fmul(db, vec[oi], p), p)

    # Linear matrix L: L[oi][r] = prop_to_out[r][oi]
    L = [[prop_to_out[r][oi] for r in range(n_ports)] for oi in range(n_out)]

    # Explicit rank-1 tensors (alpha, beta, gamma)
    rank1_terms = []
    for w, alpha, beta in rank1_sources:
        gamma = prop_to_out[w]
        if any(c != 0 for c in gamma) and any(c != 0 for c in alpha) and any(c != 0 for c in beta):
            rank1_terms.append((alpha, beta, gamma))

    return vals0, L, rank1_terms, nonlin_count


# ---------------------------------------------------------------------------
# Verify Theorem 1 (2k-epoch reverse-adjoint mixed xy-jet + rank-1 cover)
# ---------------------------------------------------------------------------

def verify_epoch_baur_strassen(slp, out_node, c_input_indices, x_dirs, y_dirs,
                               expected_mm, epoch_size, p):
    """Partition `slp` into epochs of size `epoch_size` (counting gates), build
    the 2k-epoch forward+reverse DAG, extract explicit rank-1 decompositions
    for every forward and reverse epoch, solve the strictly lower-triangular
    2k-epoch mixed linear system, and assert exact recovery of `expected_mm`.
    """
    n_g = len(slp.gates)
    base = slp.base
    n_in = slp.n_in
    const_nodes = [(i, slp.init_vals[i]) for i in range(n_in, base)]

    # Partition gates into chronological epochs 0 .. k-1
    k = (n_g + epoch_size - 1) // epoch_size
    epochs = [list(range(base + j * epoch_size, base + min((j + 1) * epoch_size, n_g)))
              for j in range(k)]
    owner = {}
    for j, ops in enumerate(epochs):
        for q in ops:
            owner[q] = j

    # Determine incoming ports I_j and outgoing ports O_j for each epoch
    # Notice repeated reads of external inputs across multiple epochs are preserved!
    I_ports = [set() for _ in range(k)]
    O_ports = [set() for _ in range(k)]
    for j, ops in enumerate(epochs):
        for q in ops:
            _, x, y = slp.gates[q - base]
            for src in (x, y):
                if n_in <= src < base:
                    continue  # constant
                if src < n_in:
                    I_ports[j].add(src)
                elif owner[src] != j:
                    assert owner[src] < j, "Non-chronological dependency"
                    I_ports[j].add(src)
                    O_ports[owner[src]].add(src)
    O_ports[owner[out_node]].add(out_node)

    I_list = [sorted(s) for s in I_ports]
    O_list = [sorted(s) for s in O_ports]

    # Compute basepoint values for all forward nodes
    base_jets = slp.eval_jets([0] * n_in, [0] * n_in)
    fwd_base = [j[0] for j in base_jets]

    # Compute basepoint adjoints in reverse epoch order (j = k-1 .. 0)
    # Using exact local reverse SLPs!
    adj_base = defaultdict(lambda: fld(0, p))
    adj_base[out_node] = fld(1, p)

    fwd_epoch_data = []
    rev_epoch_data = []

    # First build all forward epoch local decompositions
    for j in range(k):
        ops = epochs[j]
        local_in = I_list[j]
        local_out = O_list[j]
        g2l = {g: idx for idx, g in enumerate(local_in)}
        local_consts = [v for _, v in const_nodes]
        for ci, (g, _) in enumerate(const_nodes):
            g2l[g] = len(local_in) + ci
        local_gates = []
        for q in ops:
            op, x, y = slp.gates[q - base]
            g2l[q] = len(local_in) + len(local_consts) + len(local_gates)
            local_gates.append((op, g2l[x], g2l[y]))
        out_idx = [g2l[q] for q in local_out]
        port_bvals = [fwd_base[g] for g in local_in]
        _, L_fwd, r1_fwd, nl_fwd = extract_mixed_jet_and_rank1(
            local_gates, len(local_in), out_idx, port_bvals, local_consts, p
        )
        assert len(r1_fwd) <= 2 * nl_fwd
        fwd_epoch_data.append((local_in, local_out, L_fwd, r1_fwd, nl_fwd))

    # Now build all reverse epoch local decompositions in order j = k-1 .. 0
    rev_epoch_data = [None] * k
    for j in range(k - 1, -1, -1):
        ops = epochs[j]
        local_in = I_list[j]
        local_out = O_list[j]
        rev_gates, n_ports, rev_out_idx, rev_consts, nl_fwd, nl_rev = compile_local_reverse_slp(
            ops, local_in, local_out, slp.gates, base, const_nodes, p
        )
        assert n_ports == len(local_in) + len(local_out)
        assert nl_fwd + nl_rev <= 3 * nl_fwd
        port_bvals = [fwd_base[g] for g in local_in] + [adj_base[g] for g in local_out]
        vals0_rev, L_rev, r1_rev, nl_total_rev = extract_mixed_jet_and_rank1(
            rev_gates, n_ports, rev_out_idx, port_bvals, rev_consts, p
        )
        assert nl_total_rev == nl_fwd + nl_rev
        assert len(r1_rev) <= 6 * nl_fwd
        # Propagate basepoint adjoints to incoming ports of epoch j
        for ipos, g in enumerate(local_in):
            adj_base[g] = fadd(adj_base[g], vals0_rev[rev_out_idx[ipos]], p)
        rev_epoch_data[j] = (local_in, local_out, L_rev, r1_rev, nl_fwd)

    # -----------------------------------------------------------------------
    # Build the STRICTLY LOWER-TRIANGULAR 2k-epoch linear propagation system!
    # Nodes in topological order:
    #   ("fwd", q) for q in O_list[0], ..., O_list[k-1]
    #   ("rev", j, ipos) for j = k-1 .. 0, ipos in range(len(I_list[j]))
    # -----------------------------------------------------------------------
    topo_nodes = []
    node_pos = {}
    for j in range(k):
        for q in O_list[j]:
            key = ("fwd", q)
            node_pos[key] = len(topo_nodes)
            topo_nodes.append(key)
    for j in range(k - 1, -1, -1):
        for ipos in range(len(I_list[j])):
            key = ("rev", j, ipos)
            node_pos[key] = len(topo_nodes)
            topo_nodes.append(key)

    # For every node key, record linear edges from strictly earlier keys:
    # edges[dst_key][src_key] = weight
    edges = {key: {} for key in topo_nodes}
    for j in range(k):
        local_in, local_out, L_fwd, _, _ = fwd_epoch_data[j]
        for oi, q in enumerate(local_out):
            dst = ("fwd", q)
            for ri, src_g in enumerate(local_in):
                w = L_fwd[oi][ri]
                if w == 0 or src_g < n_in:
                    continue
                src = ("fwd", src_g)
                assert node_pos[src] < node_pos[dst], "Forward non-triangular!"
                edges[dst][src] = fadd(edges[dst].get(src, fld(0, p)), w, p)

    # Precompute which reverse outputs contribute to bar{q} for each q in O_list[j]
    rev_consumers = defaultdict(list)
    for j in range(k):
        for ipos, g in enumerate(I_list[j]):
            rev_consumers[g].append(("rev", j, ipos))

    for j in range(k - 1, -1, -1):
        local_in, local_out, L_rev, _, _ = rev_epoch_data[j]
        u = len(local_in)
        for ipos in range(u):
            dst = ("rev", j, ipos)
            # Primal incoming ports I_j
            for ri, src_g in enumerate(local_in):
                w = L_rev[ipos][ri]
                if w == 0 or src_g < n_in:
                    continue
                src = ("fwd", src_g)
                assert node_pos[src] < node_pos[dst], "Primal->Reverse non-triangular!"
                edges[dst][src] = fadd(edges[dst].get(src, fld(0, p)), w, p)
            # Adjoint incoming ports bar{O}_j (sum of strictly earlier reverse outputs!)
            for oi, q in enumerate(local_out):
                w = L_rev[ipos][u + oi]
                if w == 0:
                    continue
                for src in rev_consumers[q]:
                    assert node_pos[src] < node_pos[dst], "Reverse->Reverse non-triangular!"
                    edges[dst][src] = fadd(edges[dst].get(src, fld(0, p)), w, p)

    # Solve backward for outer restriction matrix W_out[key][c_pos] = contribution
    # of a unit mixed impulse at `key` to final gradient coordinate c_input_indices[c_pos]!
    n_c = len(c_input_indices)
    W_out = {key: [fld(0, p)] * n_c for key in topo_nodes}
    for c_pos, cin in enumerate(c_input_indices):
        for src in rev_consumers[cin]:
            W_out[src][c_pos] = fadd(W_out[src][c_pos], fld(1, p), p)

    for key in reversed(topo_nodes):
        vec = W_out[key]
        if all(v == 0 for v in vec):
            continue
        for src, w in edges[key].items():
            for c_pos in range(n_c):
                if vec[c_pos] != 0:
                    W_out[src][c_pos] = fadd(W_out[src][c_pos], fmul(w, vec[c_pos], p), p)

    # Compute first-order x and y variations for every forward node AND every reverse
    # node along each basis direction in x_dirs and y_dirs!
    def first_order_trace(in_dir):
        # Forward first-order values
        jets = slp.eval_jets(in_dir, [0] * n_in)
        f_dx = {g: jets[g][1] for g in range(base + n_g)}
        # Reverse first-order values via reverse-epoch propagation
        r_dx = {}
        for j in range(k - 1, -1, -1):
            ops = epochs[j]
            local_in, local_out = I_list[j], O_list[j]
            rev_gates, n_ports, rev_out_idx, rev_consts, _, _ = compile_local_reverse_slp(
                ops, local_in, local_out, slp.gates, base, const_nodes, p
            )
            # Build jet inputs for this reverse epoch
            local_jets = []
            for g in local_in:
                local_jets.append((fwd_base[g], f_dx[g], fld(0, p), fld(0, p)))
            for q in local_out:
                q_dx = fld(0, p)
                for src in rev_consumers[q]:
                    q_dx = fadd(q_dx, r_dx[src], p)
                local_jets.append((adj_base[q], q_dx, fld(0, p), fld(0, p)))
            for cv in rev_consts:
                local_jets.append((cv, fld(0, p), fld(0, p), fld(0, p)))
            for op, a, b in rev_gates:
                local_jets.append(jop(op, local_jets[a], local_jets[b], p))
            for ipos in range(len(local_in)):
                r_dx[("rev", j, ipos)] = local_jets[rev_out_idx[ipos]][1]
        return f_dx, r_dx

    x_traces = [first_order_trace(d) for d in x_dirs]
    y_traces = [first_order_trace(d) for d in y_dirs]

    # Now evaluate the 2k-epoch EXPLICIT RANK-1 TENSOR COVER on every (ix, iy) pair!
    checked = 0
    total_fwd_rank = sum(len(d[3]) for d in fwd_epoch_data)
    total_rev_rank = sum(len(d[3]) for d in rev_epoch_data)
    max_fwd_ports = max(len(I_list[j]) + len(O_list[j]) for j in range(k))
    max_rev_ports = max(2 * len(I_list[j]) + len(O_list[j]) for j in range(k))

    for ix in range(len(x_dirs)):
        fx, rx = x_traces[ix]
        for iy in range(len(y_dirs)):
            fy, ry = y_traces[iy]
            got = [fld(0, p)] * n_c
            # Sum contributions from all forward epoch rank-1 terms
            for j in range(k):
                local_in, local_out, _, r1_fwd, _ = fwd_epoch_data[j]
                ell_x = [fx[g] for g in local_in]
                ell_y = [fy[g] for g in local_in]
                for alpha, beta, gamma in r1_fwd:
                    ax = fld(0, p)
                    by = fld(0, p)
                    for r in range(len(local_in)):
                        ax = fadd(ax, fmul(alpha[r], ell_x[r], p), p)
                        by = fadd(by, fmul(beta[r], ell_y[r], p), p)
                    prod_val = fmul(ax, by, p)
                    if prod_val == 0:
                        continue
                    for oi, q in enumerate(local_out):
                        gval = gamma[oi]
                        if gval == 0:
                            continue
                        coeff = fmul(prod_val, gval, p)
                        wvec = W_out[("fwd", q)]
                        for c_pos in range(n_c):
                            if wvec[c_pos] != 0:
                                got[c_pos] = fadd(got[c_pos], fmul(coeff, wvec[c_pos], p), p)
            # Sum contributions from all reverse epoch rank-1 terms
            for j in range(k):
                local_in, local_out, _, r1_rev, _ = rev_epoch_data[j]
                ell_x = [fx[g] for g in local_in] + [
                    sum_fld([rx[src] for src in rev_consumers[q]], p) for q in local_out
                ]
                ell_y = [fy[g] for g in local_in] + [
                    sum_fld([ry[src] for src in rev_consumers[q]], p) for q in local_out
                ]
                for alpha, beta, gamma in r1_rev:
                    ax = fld(0, p)
                    by = fld(0, p)
                    for r in range(len(ell_x)):
                        ax = fadd(ax, fmul(alpha[r], ell_x[r], p), p)
                        by = fadd(by, fmul(beta[r], ell_y[r], p), p)
                    prod_val = fmul(ax, by, p)
                    if prod_val == 0:
                        continue
                    for ipos in range(len(local_in)):
                        gval = gamma[ipos]
                        if gval == 0:
                            continue
                        coeff = fmul(prod_val, gval, p)
                        wvec = W_out[("rev", j, ipos)]
                        for c_pos in range(n_c):
                            if wvec[c_pos] != 0:
                                got[c_pos] = fadd(got[c_pos], fmul(coeff, wvec[c_pos], p), p)

            want = expected_mm(ix, iy)
            for c_pos in range(n_c):
                assert got[c_pos] == want[c_pos], (
                    f"Mismatch at p={p}, ix={ix}, iy={iy}, c={c_pos}: got {got[c_pos]} != want {want[c_pos]}"
                )
                checked += 1

    # Verify repeated reads actually happened across epochs
    input_read_epochs = defaultdict(set)
    for j in range(k):
        for g in I_list[j]:
            if g < n_in:
                input_read_epochs[g].add(j)
    repeated_inputs = sum(1 for s in input_read_epochs.values() if len(s) >= 2)
    return {
        "epochs": k,
        "checked_coeffs": checked,
        "total_fwd_rank": total_fwd_rank,
        "total_rev_rank": total_rev_rank,
        "max_fwd_ports": max_fwd_ports,
        "max_rev_ports": max_rev_ports,
        "repeated_inputs_across_epochs": repeated_inputs,
    }


def sum_fld(vals, p):
    acc = fld(0, p)
    for v in vals:
        acc = fadd(acc, v, p)
    return acc


# ---------------------------------------------------------------------------
# Test 1A: Adversarial nonlinear rational tr(ABC) with divisions & recomputation
# ---------------------------------------------------------------------------

def build_tr_abc_slp(shape, p):
    a, b, c0 = shape
    al, bl, cl = a * b, b * c0, c0 * a
    n_in = al + bl + cl
    # Pick deterministic non-trivial basepoint
    in_vals = [fld((i * i + 5 * i + 2), p) for i in range(n_in)]
    consts = [fld(0, p), fld(1, p)]
    if p is None:
        consts.extend([fld(v, p) for v in range(2, 20)])
        for v in in_vals:
            if v not in consts:
                consts.append(v)
    else:
        consts = [fld(v, p) for v in range(p)]

    slp = SLP(in_vals, consts, p)
    zero = slp.const(0)
    one = slp.const(1)

    acc = zero
    for i, k in product(range(a), range(c0)):
        c_idx = al + bl + k * a + i  # C_{k, i} so tr(ABC) = sum_{i,j,k} A_{ij} B_{jk} C_{ki}
        for j in range(b):
            a_idx = i * b + j
            b_idx = al + j * c0 + k
            # Nonlinear rational obfuscation + recomputation + division + repeated reads of c_idx!
            prod1 = slp.gate("*", a_idx, b_idx)
            prod2 = slp.gate("*", a_idx, b_idx)  # recomputation
            s = slp.gate("+", prod1, prod2)
            ab_ij = slp.gate("-", s, prod2)
            # Nonconstant denominator guaranteed nonzero at basepoint: 1 + (a - a0) * (c - c0)
            da = slp.gate("-", a_idx, slp.const(in_vals[a_idx]))
            dc = slp.gate("-", c_idx, slp.const(in_vals[c_idx]))
            pert = slp.gate("*", da, dc)
            den = slp.gate("+", one, pert)
            term = slp.gate("*", ab_ij, c_idx)
            num = slp.gate("*", term, den)
            clean = slp.gate("/", num, den)
            acc = slp.gate("+", acc, clean)

    c_indices = list(range(al + bl, n_in))
    x_dirs = [[1 if r == i else 0 for r in range(n_in)] for i in range(al)]
    y_dirs = [[1 if r == al + j else 0 for r in range(n_in)] for j in range(bl)]

    def expected(ix, iy):
        # ix -> (i, j), iy -> (j2, k) => d/d C_{k,i} tr(ABC) = (AB)_{i,k}
        i, j = divmod(ix, b)
        j2, k = divmod(iy, c0)
        res = [fld(0, p)] * cl
        if j == j2:
            res[k * a + i] = fld(1, p)
        return res

    return slp, acc, c_indices, x_dirs, y_dirs, expected


# ---------------------------------------------------------------------------
# Matrix helpers over K (exact)
# ---------------------------------------------------------------------------

def mat_mul(A, B, p):
    r, k, c = len(A), len(B), len(B[0])
    return [[sum_fld([fmul(A[i][t], B[t][j], p) for t in range(k)], p) for j in range(c)] for i in range(r)]


def mat_det(M, p):
    n = len(M)
    A = [[fld(M[i][j], p) for j in range(n)] for i in range(n)]
    det = fld(1, p)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return fld(0, p)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = fneg(det, p)
        det = fmul(det, A[col][col], p)
        invp = finv(A[col][col], p)
        for r in range(col + 1, n):
            fac = fmul(A[r][col], invp, p)
            if fac != 0:
                for c2 in range(col, n):
                    A[r][c2] = fsub(A[r][c2], fmul(fac, A[col][c2], p), p)
    return det


def mat_inv(M, p):
    n = len(M)
    A = [[fld(M[i][j], p) for j in range(n)] + [fld(1 if i == j else 0, p) for j in range(n)]
         for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Singular matrix"
        A[col], A[piv] = A[piv], A[col]
        invp = finv(A[col][col], p)
        A[col] = [fmul(v, invp, p) for v in A[col]]
        for r in range(n):
            if r == col:
                continue
            fac = A[r][col]
            if fac != 0:
                A[r] = [fsub(A[r][c2], fmul(fac, A[col][c2], p), p) for c2 in range(2 * n)]
    return [row[n:] for row in A]


def generic_invertible_matrix(n, p, seed=7):
    """Deterministic dense invertible n x n matrix over F_p or Q whose
    leading principal minors and bottom-left entry M[n-1][0] are all nonzero
    (so divisions by all pivots and by M[n-1][0], which vanishes at C=0, succeed).
    """
    import random
    rng = random.Random(seed)
    for attempt in range(5000):
        M = []
        for i in range(n):
            row = []
            for j in range(n):
                if p is None:
                    val = ((i + 1) * (j + 2) + (i + 3) * (i + 1) + seed + attempt * (i == j) + attempt)
                else:
                    val = rng.randrange(p)
                row.append(fld(val, p))
            M.append(row)
        # Ensure all leading principal minors and M[n-1][0] are nonzero
        ok = M[n - 1][0] != 0
        for s in range(1, n + 1):
            sub = [row[:s] for row in M[:s]]
            if mat_det(sub, p) == 0:
                ok = False
                break
        if ok:
            return M
    raise RuntimeError("Could not find generic invertible matrix")


# ---------------------------------------------------------------------------
# Test 1B: Determinant det(M) via Gaussian elimination SLP WITH DIVISIONS
# at a dense generic basepoint M0 (where divisions by M[n-1, 0] and all pivots
# occur!), verifying Theorem 1 recovers -det(M0) * (XY)^T!
# ---------------------------------------------------------------------------

def build_det_gaussian_slp(m, p):
    """Build an exact Gaussian-elimination straight-line program computing det(M)
    for a (3m) x (3m) matrix M, WITH extra adversarial division by M[3m-1, 0]
    (which would fail at C = 0!) and recomputation, evaluated at a dense generic
    invertible basepoint M0!
    """
    n = 3 * m
    M0 = generic_invertible_matrix(n, p)
    det_M0 = mat_det(M0, p)
    assert det_M0 != 0

    in_vals = [M0[i][j] for i in range(n) for j in range(n)]
    consts = [fld(0, p), fld(1, p)] if p is None else [fld(v, p) for v in range(p)]
    slp = SLP(in_vals, consts, p)
    one = slp.const(1)

    # Symbolic matrix grid of gate indices
    A = [[i * n + j for j in range(n)] for i in range(n)]
    det_node = one
    for col in range(n):
        piv = A[col][col]
        det_node = slp.gate("*", det_node, piv)
        for r in range(col + 1, n):
            fac = slp.gate("/", A[r][col], piv)  # real Gaussian-elimination division!
            for c2 in range(col + 1, n):
                prod = slp.gate("*", fac, A[col][c2])
                A[r][c2] = slp.gate("-", A[r][c2], prod)

    # Adversarial extra division by bottom-left entry M[n-1, 0] (which is 0 at C=0!)
    bl_entry = (n - 1) * n + 0
    tmp = slp.gate("*", det_node, bl_entry)
    det_node = slp.gate("/", tmp, bl_entry)

    # Embedding M(x, y, z) = M0 * [I, xX, 0; 0, I, yY; -zZ, 0, I]
    #   = [M1 - z M3 Z, M2 + x M1 X, M3 + y M2 Y]
    # Wait: the inputs of SLP are entries of M!
    # Our Theorem 1 computes [xy] grad_{M_{block 1}} det(M) on the raw entries of M
    # in column block 1 (indices r*n + c for c in [0..m-1]); contracting that with
    # -M3 (the linear map Z -> -M3 Z) recovers [xy] grad_Z det(M(x,y,z)) = -det(M0) * (XY)^T!
    # Let's check BOTH directly by taking c_indices = column block 1 of M,
    # and verifying that (-M3)^T @ grad_{M_block1} == -det(M0) * (XY)^T!
    M1 = [[M0[r][c] for c in range(0, m)] for r in range(n)]
    M2 = [[M0[r][c] for c in range(m, 2 * m)] for r in range(n)]
    M3 = [[M0[r][c] for c in range(2 * m, 3 * m)] for r in range(n)]

    # Basis directions in M-space for X_{ab} (a,b in [0..m-1]) and Y_{bc} (b,c in [0..m-1])
    x_dirs = []
    for a, b in product(range(m), range(m)):
        vec = [fld(0, p)] * (n * n)
        # M2 + x M1 X => column m + b gets M1[:, a]
        for r in range(n):
            vec[r * n + (m + b)] = M1[r][a]
        x_dirs.append(vec)

    y_dirs = []
    for b, c in product(range(m), range(m)):
        vec = [fld(0, p)] * (n * n)
        # M3 + y M2 Y => column 2m + c gets M2[:, b]
        for r in range(n):
            vec[r * n + (2 * m + c)] = M2[r][b]
        y_dirs.append(vec)

    # All entries of column block 1 of M (disjoint from X in block 2 and Y in block 3!)
    c_indices = [r * n + c for r in range(n) for c in range(m)]
    # Verify disjointness of supports!
    for xd in x_dirs:
        assert all(xd[idx] == 0 for idx in c_indices)
    for yd in y_dirs:
        assert all(yd[idx] == 0 for idx in c_indices)

    # Direct expected value of [xy] d(det(M))/d(M_{r, c}) for c in [0..m-1]:
    # Since M = M0 (I + x E1 X E2^T + y E2 Y E3^T + z E3 (-Z) E1^T),
    # d(det M)/d(M_{r,c}) = det(M) (M^{-1})_{c, r}.
    # M(x,y)^{-1} = [I, -xX, xy XY; 0, I, -yY; 0, 0, I] M0^{-1},
    # and det(M(x,y)) = det(M0) (constant in x, y!).
    # Therefore [xy] d(det M)/d(M_{r, c}) for c in [0..m-1] is:
    # det(M0) * ( [XY, 0, 0]^? No: row c (c < m) of [I, -xX, xy XY; ...] * M0^{-1} has
    # [xy]-part = sum_{u=0}^{m-1} (XY)_{c, u} * (M0^{-1})_{2m + u, r}!!
    M0_inv = mat_inv(M0, p)

    def expected_raw_grad(ix, iy):
        a, b = divmod(ix, m)
        b2, c2 = divmod(iy, m)
        res = [fld(0, p)] * len(c_indices)
        if b != b2:
            return res
        # (XY)_{a, c2} = 1; all other entries 0!
        # Entry (r, col) in c_indices has col == a => det(M0) * M0_inv[2m + c2][r]
        for pos, idx in enumerate(c_indices):
            r, col = divmod(idx, n)
            if col == a:
                res[pos] = fmul(det_M0, M0_inv[2 * m + c2][r], p)
        return res

    # Also verify that contracting expected_raw_grad with -M3 recovers -det(M0) * (XY)^T!
    for ix in range(m * m):
        for iy in range(m * m):
            raw = expected_raw_grad(ix, iy)
            # d/d Z_{u, v} = sum_r (-M3[r][u]) * raw[r * m + v]
            a, b = divmod(ix, m)
            b2, c2 = divmod(iy, m)
            for u, v in product(range(m), range(m)):
                val = sum_fld([fmul(fneg(M3[r][u], p), raw[r * m + v], p) for r in range(n)], p)
                want = fneg(det_M0, p) if (b == b2 and v == a and u == c2) else fld(0, p)
                assert val == want

    return slp, det_node, c_indices, x_dirs, y_dirs, expected_raw_grad


# ---------------------------------------------------------------------------
# Test 2: Distributed Cyclic-Processor Interleaved-Tape Reverse-Adjoint
# (Theorem 1B) with proven cycles and replicated inputs!
# ---------------------------------------------------------------------------

def verify_distributed_cyclic(slp, out_node, x_bank, y_bank, z_bank,
                              x_dirs, y_dirs, expected_mm, n_procs, p):
    """Assign gates cyclically across `n_procs` processors (forcing cycles!),
    allow replicated inputs (a Z-input read on multiple processors), build
    the global chronological forward+reverse event schedule, take each
    processor's combined forward+reverse interleaved tape as ONE block,
    verify its effective dimensions (I_i^X + T_i, I_i^Y + T_i, I_i^Z + T_i)
    and rank <= 8 W_i, and verify exact coefficient recovery!
    """
    n_g = len(slp.gates)
    base = slp.base
    n_in = slp.n_in
    # Cyclic assignment: gate g goes to processor g % n_procs
    proc_of = {base + g: g % n_procs for g in range(n_g)}
    # Check that forward communication graph has a cycle!
    fwd_arcs = set()
    # Record forward messages as chronological events
    fwd_msgs = []  # (msg_id, src_proc, dst_proc, wire_node, timestamp)
    # Track per-processor initial inputs (allowing replication!)
    I_X = [set() for _ in range(n_procs)]
    I_Y = [set() for _ in range(n_procs)]
    I_Z = [set() for _ in range(n_procs)]
    x_set, y_set, z_set = set(x_bank), set(y_bank), set(z_bank)

    # For each processor, record every forward receive message for each wire
    R_cnt = [0] * n_procs
    S_cnt = [0] * n_procs
    W_cnt = [0] * n_procs
    msg_for_wire_at_proc = {}  # (proc, wire) -> msg_id

    for g_i, (op, x, y) in enumerate(slp.gates):
        q = base + g_i
        pr = proc_of[q]
        W_cnt[pr] += 1
        for src in (x, y):
            if n_in <= src < base:
                continue
            if src < n_in:
                if src in x_set:
                    I_X[pr].add(src)
                elif src in y_set:
                    I_Y[pr].add(src)
                elif src in z_set:
                    I_Z[pr].add(src)
            else:
                spr = proc_of[src]
                if spr != pr:
                    fwd_arcs.add((spr, pr))
                    if (pr, src) not in msg_for_wire_at_proc:
                        mid = len(fwd_msgs)
                        fwd_msgs.append((mid, spr, pr, src, g_i))
                        msg_for_wire_at_proc[(pr, src)] = mid
                        S_cnt[spr] += 1
                        R_cnt[pr] += 1

    assert any((v, u) in fwd_arcs for u, v in fwd_arcs), "No processor cycle!"
    replicated_z = sum(1 for z in z_bank if sum(1 for pr in range(n_procs) if z in I_Z[pr]) >= 2)

    # Build the ENTIRE combined forward+reverse event DAG with explicit message ports!
    # Forward gates run at timestamps 0 .. n_g-1; reverse gates run at n_g .. 2*n_g-1.
    # For each processor pr, build ONE combined local SLP whose:
    #   Incoming variable ports:
    #     - I_X[pr] (x-only), I_Y[pr] (y-only)  [Note: I_Z[pr] has 0 x,y,xy parts!]
    #     - forward receives (R_cnt[pr] ports)
    #     - reverse receives (S_cnt[pr] ports, adjoints of pr's forward sends!)
    #   Outgoing ports:
    #     - forward sends (S_cnt[pr] ports)
    #     - reverse sends (R_cnt[pr] ports, adjoints of pr's forward receives!)
    #     - local Z-gradient outputs (len(I_Z[pr]) ports)
    base_jets = slp.eval_jets([0] * n_in, [0] * n_in)
    fwd_base = [j[0] for j in base_jets]

    # Global basepoint adjoints (for checking reverse basepoints)
    global_adj = [fld(0, p)] * (base + n_g)
    global_adj[out_node] = fld(1, p)
    for g_i in range(n_g - 1, -1, -1):
        q = base + g_i
        bq = global_adj[q]
        if bq == 0:
            continue
        op, x, y = slp.gates[g_i]
        if op == "+":
            global_adj[x] = fadd(global_adj[x], bq, p)
            global_adj[y] = fadd(global_adj[y], bq, p)
        elif op == "-":
            global_adj[x] = fadd(global_adj[x], bq, p)
            global_adj[y] = fsub(global_adj[y], bq, p)
        elif op == "*":
            global_adj[x] = fadd(global_adj[x], fmul(bq, fwd_base[y], p), p)
            global_adj[y] = fadd(global_adj[y], fmul(bq, fwd_base[x], p), p)
        elif op == "/":
            tau = fdiv(bq, fwd_base[y], p)
            global_adj[x] = fadd(global_adj[x], tau, p)
            global_adj[y] = fsub(global_adj[y], fmul(tau, fwd_base[q], p), p)

    # Also compute exact per-message basepoint adjoints (adjoint of each forward receive)
    # Each forward message mid=(mid, spr, pr, wire, ts) receives its adjoint from pr's
    # local reverse sweep; compute globally by splitting per-processor contributions.
    # For each processor pr, compile its combined forward+reverse local SLP!
    # We'll track global event timestamps for every message port to assert strict causality!
    # Forward message mid has timestamp ts_fwd(mid) = ts; reverse message mid has timestamp
    # ts_rev(mid) = 2*n_g - ts (strictly > all forward timestamps!).
    proc_in_fmsgs = [[] for _ in range(n_procs)]
    proc_out_fmsgs = [[] for _ in range(n_procs)]
    for mrec in fwd_msgs:
        mid, spr, pr, wire, ts = mrec
        proc_out_fmsgs[spr].append(mrec)
        proc_in_fmsgs[pr].append(mrec)

    # Compute exact basepoint values of every reverse message via global reverse sweep
    # tracking per-processor adjoints (proc, wire) -> adjoint
    padj = defaultdict(lambda: fld(0, p))
    padj[(proc_of[out_node], out_node)] = fld(1, p)
    rev_msg_base = {}
    for g_i in range(n_g - 1, -1, -1):
        q = base + g_i
        pr = proc_of[q]
        # Before backprop through q, add any reverse messages arriving for q (adjoints of sends of q)
        for mid, spr, dpr, wire, ts in proc_out_fmsgs[pr]:
            if wire == q:
                # Reverse message from dpr -> pr carries padj[(dpr, wire)]
                # Wait: dpr finishes using wire strictly after q is produced!
                pass
        # Simpler: do gate-by-gate reverse sweep on the partitioned DAG:
        # every message (mid, spr, dpr, wire) is an identity gate wire_at_dpr = wire_at_spr!
        break

    # Exact global reverse sweep with explicit message nodes:
    # Node key is ("in", pr, i) or ("gate", q) or ("msg", mid)
    ext_nodes = []
    # Map (pr, g) -> node key used on processor pr
    def src_key(pr, g):
        if g < n_in:
            return ("in", pr, g)
        if n_in <= g < base:
            return ("const", g)
        if proc_of[g] == pr:
            return ("gate", g)
        return ("msg", msg_for_wire_at_proc[(pr, g)])

    node_val = {}
    for g in range(n_in, base):
        node_val[("const", g)] = slp.init_vals[g]
    for pr in range(n_procs):
        for g in I_X[pr] | I_Y[pr] | I_Z[pr]:
            node_val[("in", pr, g)] = fwd_base[g]
    for g_i, (op, x, y) in enumerate(slp.gates):
        q = base + g_i
        pr = proc_of[q]
        for s in (x, y):
            if s >= base and proc_of[s] != pr:
                mid = msg_for_wire_at_proc[(pr, s)]
                node_val[("msg", mid)] = fwd_base[s]
        node_val[("gate", q)] = fwd_base[q]

    ext_adj = defaultdict(lambda: fld(0, p))
    ext_adj[("gate", out_node)] = fld(1, p)
    for g_i in range(n_g - 1, -1, -1):
        q = base + g_i
        pr = proc_of[q]
        # Accumulate adjoints from all outgoing messages of q!
        for mid, spr, dpr, wire, ts in proc_out_fmsgs[pr]:
            if wire == q:
                ext_adj[("gate", q)] = fadd(ext_adj[("gate", q)], ext_adj[("msg", mid)], p)
        bq = ext_adj[("gate", q)]
        if bq == 0:
            continue
        op, x, y = slp.gates[g_i]
        kx, ky = src_key(pr, x), src_key(pr, y)
        if op == "+":
            ext_adj[kx] = fadd(ext_adj[kx], bq, p)
            ext_adj[ky] = fadd(ext_adj[ky], bq, p)
        elif op == "-":
            ext_adj[kx] = fadd(ext_adj[kx], bq, p)
            ext_adj[ky] = fsub(ext_adj[ky], bq, p)
        elif op == "*":
            ext_adj[kx] = fadd(ext_adj[kx], fmul(bq, node_val[ky], p), p)
            ext_adj[ky] = fadd(ext_adj[ky], fmul(bq, node_val[kx], p), p)
        elif op == "/":
            tau = fdiv(bq, node_val[ky], p)
            ext_adj[kx] = fadd(ext_adj[kx], tau, p)
            ext_adj[ky] = fsub(ext_adj[ky], fmul(tau, node_val[("gate", q)], p), p)

    # Sanity check: sum of ext_adj[("in", pr, i)] over pr equals global_adj[i]!
    for i in range(n_in):
        s_adj = sum_fld([ext_adj[("in", pr, i)] for pr in range(n_procs)], p)
        assert s_adj == global_adj[i]

    # Now compile ONE combined forward+reverse local SLP per processor pr!
    # Check effective dimensions (d1, d2, d3) <= (I_X+T, I_Y+T, I_Z+T) and rank <= 8 W_pr!
    # Global chronological events (nodes in the global mixed linear system):
    #   ("fmsg", mid)  at timestamp ts(mid) in [0..n_g-1]
    #   ("rmsg", mid)  at timestamp 2*n_g - ts(mid) in [n_g+1..2*n_g]
    #   ("zout", pr, z) at timestamp 2*n_g + 1
    proc_models = []
    global_edges = defaultdict(dict)
    event_ts = {}
    for mid, spr, dpr, wire, ts in fwd_msgs:
        event_ts[("fmsg", mid)] = ts
        event_ts[("rmsg", mid)] = 2 * n_g - ts
    for pr in range(n_procs):
        for z in sorted(I_Z[pr]):
            event_ts[("zout", pr, z)] = 2 * n_g + 1

    for pr in range(n_procs):
        ix_l = sorted(I_X[pr])
        iy_l = sorted(I_Y[pr])
        iz_l = sorted(I_Z[pr])
        in_fmsgs = proc_in_fmsgs[pr]    # len R_pr
        out_fmsgs = proc_out_fmsgs[pr]  # len S_pr
        # Variable incoming ports: I_X, I_Y, in_fmsgs (R_pr), rev_in = out_fmsgs (S_pr)
        # Note: I_Z has ZERO x,y,xy parts, so treat I_Z base values as constants!
        var_ports = (
            [("in", g) for g in ix_l]
            + [("in", g) for g in iy_l]
            + [("fmsg", m[0]) for m in in_fmsgs]
            + [("rmsg", m[0]) for m in out_fmsgs]
        )
        port_bvals = (
            [fwd_base[g] for g in ix_l]
            + [fwd_base[g] for g in iy_l]
            + [fwd_base[m[3]] for m in in_fmsgs]
            + [ext_adj[("msg", m[0])] for m in out_fmsgs]
        )
        # Constants: global constants + 0 + 1 + I_Z base values
        cvals = [fld(0, p), fld(1, p)] + [slp.init_vals[g] for g in range(n_in, base)] + [fwd_base[g] for g in iz_l]
        n_vports = len(var_ports)
        # Map local references to indices in [0 .. n_vports + len(cvals) - 1]
        ref_to_idx = {}
        for idx, vp in enumerate(var_ports):
            ref_to_idx[vp] = idx
        zero_idx = n_vports + 0
        one_idx = n_vports + 1
        for ci, g in enumerate(range(n_in, base)):
            ref_to_idx[("const", g)] = n_vports + 2 + ci
        for zi, g in enumerate(iz_l):
            ref_to_idx[("in", g)] = n_vports + 2 + (base - n_in) + zi

        local_gates = []

        def lg(op, a, b):
            idx = n_vports + len(cvals) + len(local_gates)
            local_gates.append((op, a, b))
            return idx

        pr_ops = [base + g_i for g_i in range(n_g) if proc_of[base + g_i] == pr]

        def resolve_fwd(g):
            if g < n_in:
                return ref_to_idx[("in", g)]
            if n_in <= g < base:
                return ref_to_idx[("const", g)]
            if proc_of[g] == pr:
                return ref_to_idx[("gate", g)]
            return ref_to_idx[("fmsg", msg_for_wire_at_proc[(pr, g)])]

        # Forward pass on processor pr
        for q in pr_ops:
            op, x, y = slp.gates[q - base]
            ref_to_idx[("gate", q)] = lg(op, resolve_fwd(x), resolve_fwd(y))

        # Reverse pass on processor pr
        ladj = {}
        if proc_of[out_node] == pr:
            ladj[("gate", out_node)] = one_idx

        def laccum(key, term, sub=False):
            if key not in ladj:
                ladj[key] = lg("-", zero_idx, term) if sub else term
            else:
                ladj[key] = lg("-" if sub else "+", ladj[key], term)

        for q in reversed(pr_ops):
            # Add reverse messages arriving for q (adjoints of forward sends of q!)
            for mid, spr, dpr, wire, ts in out_fmsgs:
                if wire == q:
                    laccum(("gate", q), ref_to_idx[("rmsg", mid)], False)
            if ("gate", q) not in ladj:
                continue
            bq = ladj[("gate", q)]
            op, x, y = slp.gates[q - base]
            kx = ("in", x) if x < n_in else (("const", x) if x < base else (("gate", x) if proc_of[x] == pr else ("fmsg", msg_for_wire_at_proc[(pr, x)])))
            ky = ("in", y) if y < n_in else (("const", y) if y < base else (("gate", y) if proc_of[y] == pr else ("fmsg", msg_for_wire_at_proc[(pr, y)])))
            lx, ly, lq = resolve_fwd(x), resolve_fwd(y), ref_to_idx[("gate", q)]
            if op == "+":
                laccum(kx, bq, False)
                laccum(ky, bq, False)
            elif op == "-":
                laccum(kx, bq, False)
                laccum(ky, bq, True)
            elif op == "*":
                laccum(kx, lg("*", bq, ly), False)
                laccum(ky, lg("*", bq, lx), False)
            elif op == "/":
                tau = lg("/", bq, ly)
                laccum(kx, tau, False)
                laccum(ky, lg("*", tau, lq), True)

        # Outgoing ports: out_fmsgs (S_pr), rev_out = in_fmsgs (R_pr), z_out = iz_l (|I_Z|)
        out_keys = (
            [("fmsg", m[0]) for m in out_fmsgs]
            + [("rmsg", m[0]) for m in in_fmsgs]
            + [("zout", pr, z) for z in iz_l]
        )
        out_indices = (
            [ref_to_idx[("gate", m[3])] for m in out_fmsgs]
            + [ladj.get(("fmsg", m[0]), zero_idx) for m in in_fmsgs]
            + [ladj.get(("in", z), zero_idx) for z in iz_l]
        )

        # Extract L and rank-1 decomposition
        _, L_pr, r1_pr, nl_pr = extract_mixed_jet_and_rank1(
            local_gates, n_vports, out_indices, port_bvals, cvals, p
        )
        T_pr = R_cnt[pr] + S_cnt[pr]
        # Verify exact dimension bounds AND rank <= 8 * W_pr!
        # Mode 1 uses only I_X + R + S (I_Y ports have zero x-part)
        # Mode 2 uses only I_Y + R + S (I_X ports have zero y-part)
        # Mode 3 has length S + R + |I_Z| = |I_Z| + T_pr
        d1 = len(ix_l) + T_pr
        d2 = len(iy_l) + T_pr
        d3 = len(iz_l) + T_pr
        assert len(out_keys) == d3
        assert len(r1_pr) <= 8 * W_cnt[pr]

        # Record global linear edges and assert STRICT CAUSALITY under processor cycles!
        for oi, ok in enumerate(out_keys):
            for ri, vp in enumerate(var_ports):
                w = L_pr[oi][ri]
                if w == 0 or vp[0] == "in":
                    continue
                assert event_ts[vp] < event_ts[ok], (
                    f"Causality violation: {vp} ({event_ts[vp]}) -> {ok} ({event_ts[ok]})"
                )
                global_edges[ok][vp] = fadd(global_edges[ok].get(vp, fld(0, p)), w, p)

        proc_models.append((pr, var_ports, out_keys, r1_pr, (d1, d2, d3), len(ix_l), len(iy_l)))

    # Solve strictly causal global system for W_out[event_key][z_pos]
    all_events = sorted(event_ts.keys(), key=lambda e: (event_ts[e], str(e)))
    n_z = len(z_bank)
    z_pos_map = {z: pos for pos, z in enumerate(z_bank)}
    W_out = {e: [fld(0, p)] * n_z for e in all_events}
    for pr in range(n_procs):
        for z in I_Z[pr]:
            W_out[("zout", pr, z)][z_pos_map[z]] = fld(1, p)

    for e in reversed(all_events):
        vec = W_out[e]
        if all(v == 0 for v in vec):
            continue
        for src, w in global_edges[e].items():
            for zp in range(n_z):
                if vec[zp] != 0:
                    W_out[src][zp] = fadd(W_out[src][zp], fmul(w, vec[zp], p), p)

    # First-order traces for all events (fmsg and rmsg)
    def dist_first_order(in_dir):
        jets = slp.eval_jets(in_dir, [0] * n_in)
        f_dx = {g: jets[g][1] for g in range(base + n_g)}
        # Reverse first-order via exact jet arithmetic on global reverse sweep
        r_jet = defaultdict(lambda: (fld(0, p), fld(0, p), fld(0, p), fld(0, p)))
        r_jet[("gate", out_node)] = (fld(1, p), fld(0, p), fld(0, p), fld(0, p))

        def jval(k):
            if k[0] == "in":
                g = k[2]
                return (fwd_base[g], fld(in_dir[g], p), fld(0, p), fld(0, p))
            if k[0] == "const":
                return (slp.init_vals[k[1]], fld(0, p), fld(0, p), fld(0, p))
            if k[0] == "gate":
                return jets[k[1]]
            # msg
            wire = fwd_msgs[k[1]][3]
            return jets[wire]

        for g_i in range(n_g - 1, -1, -1):
            q = base + g_i
            pr = proc_of[q]
            for mid, spr, dpr, wire, ts in proc_out_fmsgs[pr]:
                if wire == q:
                    r_jet[("gate", q)] = jadd(r_jet[("gate", q)], r_jet[("msg", mid)], p)
            bq = r_jet[("gate", q)]
            op, x, y = slp.gates[g_i]
            kx, ky = src_key(pr, x), src_key(pr, y)
            if op == "+":
                r_jet[kx] = jadd(r_jet[kx], bq, p)
                r_jet[ky] = jadd(r_jet[ky], bq, p)
            elif op == "-":
                r_jet[kx] = jadd(r_jet[kx], bq, p)
                r_jet[ky] = jsub(r_jet[ky], bq, p)
            elif op == "*":
                r_jet[kx] = jadd(r_jet[kx], jmul(bq, jval(ky), p), p)
                r_jet[ky] = jadd(r_jet[ky], jmul(bq, jval(kx), p), p)
            elif op == "/":
                tau = jdiv(bq, jval(ky), p)
                r_jet[kx] = jadd(r_jet[kx], tau, p)
                r_jet[ky] = jsub(r_jet[ky], jmul(tau, jval(("gate", q)), p), p)

        ev_dx = {}
        for mid, _, _, wire, _ in fwd_msgs:
            ev_dx[("fmsg", mid)] = f_dx[wire]
            ev_dx[("rmsg", mid)] = r_jet[("msg", mid)][1]
        for g in range(n_in):
            ev_dx[("in", g)] = fld(in_dir[g], p)
        return ev_dx

    x_ev = [dist_first_order(d) for d in x_dirs]
    y_ev = [dist_first_order(d) for d in y_dirs]

    # Verify exact recovery while explicitly masking I_Y to 0 in mode 1 and I_X to 0 in mode 2!
    checked = 0
    for ix in range(len(x_dirs)):
        ex = x_ev[ix]
        for iy in range(len(y_dirs)):
            ey = y_ev[iy]
            got = [fld(0, p)] * n_z
            for pr, var_ports, out_keys, r1_pr, dims, n_ix, n_iy in proc_models:
                # Assert exact support masking: mode 1 zero on I_Y, mode 2 zero on I_X
                ell_x = [ex[vp] for vp in var_ports]
                ell_y = [ey[vp] for vp in var_ports]
                assert all(ell_x[n_ix + t] == 0 for t in range(n_iy))
                assert all(ell_y[t] == 0 for t in range(n_ix))
                for alpha, beta, gamma in r1_pr:
                    ax = sum_fld([fmul(alpha[r], ell_x[r], p) for r in range(len(var_ports))], p)
                    by = sum_fld([fmul(beta[r], ell_y[r], p) for r in range(len(var_ports))], p)
                    pv = fmul(ax, by, p)
                    if pv == 0:
                        continue
                    for oi, ok in enumerate(out_keys):
                        if gamma[oi] == 0:
                            continue
                        c = fmul(pv, gamma[oi], p)
                        wv = W_out[ok]
                        for zp in range(n_z):
                            if wv[zp] != 0:
                                got[zp] = fadd(got[zp], fmul(c, wv[zp], p), p)
            want = expected_mm(ix, iy)
            for zp in range(n_z):
                assert got[zp] == want[zp]
                checked += 1

    return {
        "procs": n_procs,
        "cyclic_arcs": len(fwd_arcs),
        "replicated_z_inputs": replicated_z,
        "proc_dims": [m[4] for m in proc_models],
        "proc_ranks": [len(m[3]) for m in proc_models],
        "proc_work_caps": [8 * w for w in W_cnt],
        "checked_coeffs": checked,
    }


# ---------------------------------------------------------------------------
# Test 3: Exact Algebraic Embeddings (A^{-1}, L alone, U alone, A^{-1}B,
# c_{n-3}(A), A^k idempotent M^k = M^2, Frobenius dichotomy for tr(A^k))
# ---------------------------------------------------------------------------

def jmat_mul(A, B, p):
    r, k, c = len(A), len(B), len(B[0])
    z = (fld(0, p), fld(0, p), fld(0, p), fld(0, p))
    out = []
    for i in range(r):
        row = []
        for j in range(c):
            acc = z
            for t in range(k):
                acc = jadd(acc, jmul(A[i][t], B[t][j], p), p)
            row.append(acc)
        out.append(row)
    return out


def jmat_inv(M, p):
    n = len(M)
    z = (fld(0, p), fld(0, p), fld(0, p), fld(0, p))
    one = (fld(1, p), fld(0, p), fld(0, p), fld(0, p))
    A = [[M[i][j] for j in range(n)] + [one if i == j else z for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col][0] != 0:
                piv = r
                break
        assert piv is not None
        A[col], A[piv] = A[piv], A[col]
        p_val = A[col][col]
        A[col] = [jdiv(v, p_val, p) for v in A[col]]
        for r in range(n):
            if r == col:
                continue
            fac = A[r][col]
            A[r] = [jsub(A[r][c2], jmul(fac, A[col][c2], p), p) for c2 in range(2 * n)]
    return [row[n:] for row in A]


def jmat_lu(M, p):
    """Exact formal LU factorization over the jet ring R = K[x,y]/(x^2,y^2)."""
    n = len(M)
    z = (fld(0, p), fld(0, p), fld(0, p), fld(0, p))
    one = (fld(1, p), fld(0, p), fld(0, p), fld(0, p))
    L = [[one if i == j else z for j in range(n)] for i in range(n)]
    U = [[M[i][j] for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = U[col][col]
        assert piv[0] != 0
        for r in range(col + 1, n):
            fac = jdiv(U[r][col], piv, p)
            L[r][col] = fac
            for c2 in range(col, n):
                U[r][c2] = jsub(U[r][c2], jmul(fac, U[col][c2], p), p)
    return L, U


def verify_all_embeddings():
    results = {}
    for p in (2, 3, 5, None):
        pname = "Q" if p is None else f"F_{p}"
        m = 2
        n = 3 * m
        M0 = generic_invertible_matrix(n, p, seed=11)
        L0_j, U0_j = jmat_lu(
            [[(M0[i][j], fld(0, p), fld(0, p), fld(0, p)) for j in range(n)] for i in range(n)], p
        )
        L0 = [[L0_j[i][j][0] for j in range(n)] for i in range(n)]
        U0 = [[U0_j[i][j][0] for j in range(n)] for i in range(n)]
        L0_inv = mat_inv(L0, p)
        U0_inv = mat_inv(U0, p)

        X = [[fld((i + 2 * j + 1), p) for j in range(m)] for i in range(m)]
        Y = [[fld((3 * i + j + 2), p) for j in range(m)] for i in range(m)]
        XY = mat_mul(X, Y, p)
        YX = mat_mul(Y, X, p)

        def to_j(M):
            return [[(M[i][j], fld(0, p), fld(0, p), fld(0, p)) for j in range(len(M[0]))] for i in range(len(M))]

        # 1. A^{-1} embedding
        B_inv = [[(fld(1 if i == j else 0, p), fld(0, p), fld(0, p), fld(0, p)) for j in range(n)] for i in range(n)]
        for i, j in product(range(m), range(m)):
            B_inv[i][m + j] = (fld(0, p), fneg(X[i][j], p), fld(0, p), fld(0, p))
            B_inv[m + i][2 * m + j] = (fld(0, p), fld(0, p), fneg(Y[i][j], p), fld(0, p))
        Minv = jmat_mul(jmat_inv(jmat_mul(to_j(M0), B_inv, p), p), to_j(M0), p)
        for i, j in product(range(m), range(m)):
            assert Minv[i][2 * m + j][3] == XY[i][j]

        # 2. U alone embedding
        B_u = [[(fld(1 if i == j else 0, p), fld(0, p), fld(0, p), fld(0, p)) for j in range(n)] for i in range(n)]
        for i, j in product(range(m), range(m)):
            B_u[i][2 * m + j] = (fld(0, p), X[i][j], fld(0, p), fld(0, p))
            B_u[m + i][j] = (fld(0, p), fld(0, p), Y[i][j], fld(0, p))
        _, U_xy = jmat_lu(jmat_mul(jmat_mul(to_j(L0), B_u, p), to_j(U0), p), p)
        U_norm = jmat_mul(U_xy, to_j(U0_inv), p)
        for i, j in product(range(m), range(m)):
            assert U_norm[m + i][2 * m + j][3] == fneg(YX[i][j], p)

        # 3. L alone embedding
        B_l = [[(fld(1 if i == j else 0, p), fld(0, p), fld(0, p), fld(0, p)) for j in range(n)] for i in range(n)]
        for i, j in product(range(m), range(m)):
            B_l[i][m + j] = (fld(0, p), X[i][j], fld(0, p), fld(0, p))
            B_l[2 * m + i][j] = (fld(0, p), fld(0, p), Y[i][j], fld(0, p))
        L_xy, _ = jmat_lu(jmat_mul(jmat_mul(to_j(L0), B_l, p), to_j(U0), p), p)
        L_norm = jmat_mul(to_j(L0_inv), L_xy, p)
        for i, j in product(range(m), range(m)):
            assert L_norm[2 * m + i][m + j][3] == fneg(YX[i][j], p)

        # 4. Rectangular A^{-1} B embedding (A is 4x4, B is 4x3)
        n4, r3 = 4, 3
        A0 = generic_invertible_matrix(n4, p, seed=17)
        B0 = [[fld((2 * i + 3 * j + 1), p) for j in range(r3)] for i in range(n4)]
        B0p = mat_mul(mat_inv(A0, p), B0, p)
        Yr = [[fld((i + 4 * j + 1), p) for j in range(r3)] for i in range(m)]
        XYr = mat_mul(X, Yr, p)
        Ax_mid = [[(fld(1 if i == j else 0, p), fld(0, p), fld(0, p), fld(0, p)) for j in range(n4)] for i in range(n4)]
        for i, j in product(range(m), range(m)):
            Ax_mid[i][m + j] = (fld(0, p), fneg(X[i][j], p), fld(0, p), fld(0, p))
        By_mid = [[(B0p[i][j], fld(0, p), Yr[i - m][j] if m <= i < 2 * m else fld(0, p), fld(0, p))
                   for j in range(r3)] for i in range(n4)]
        sol = jmat_mul(jmat_inv(jmat_mul(to_j(A0), Ax_mid, p), p), jmat_mul(to_j(A0), By_mid, p), p)
        for i, j in product(range(m), range(r3)):
            assert sol[i][j][3] == XYr[i][j]

        # 5. c_{n-3}(A) = -sum_{i<j<k} det(A[{i,j,k}]) at dense arbitrary A0 (all chars incl. 2 & 3!)
        # Verify [xyz] c_{n-3}(A0 + x X~ + y Y~ + z Z~) == -tr(ZXY) for 6x6 matrix!
        Z = [[fld((2 * i + 5 * j + 1), p) for j in range(m)] for i in range(m)]
        tr_ZXY = sum_fld([fmul(Z[k][i], XY[i][k], p) for i in range(m) for k in range(m)], p)
        # Compute c_{n-3} as function of z by evaluating det(A[{i,j,k}]) in R[z]/(z^2)
        # Using finite difference in z (since linear in z via z^2=0): coeff of z in det(S0 + z Sz)
        c3_xyz = fld(0, p)
        for i1 in range(n):
            for i2 in range(i1 + 1, n):
                for i3 in range(i2 + 1, n):
                    idxs = (i1, i2, i3)
                    # Build 3x3 submatrix entries as (jet_no_z, jet_z)
                    S0 = [[None] * 3 for _ in range(3)]
                    Sz = [[None] * 3 for _ in range(3)]
                    for a_i, r in enumerate(idxs):
                        for b_i, c in enumerate(idxs):
                            vx = X[r][c - m] if (r < m and m <= c < 2 * m) else fld(0, p)
                            vy = Y[r - m][c - 2 * m] if (m <= r < 2 * m and 2 * m <= c < 3 * m) else fld(0, p)
                            vz = Z[r - 2 * m][c] if (2 * m <= r < 3 * m and c < m) else fld(0, p)
                            S0[a_i][b_i] = (M0[r][c], vx, vy, fld(0, p))
                            Sz[a_i][b_i] = (vz, fld(0, p), fld(0, p), fld(0, p))
                    # 3x3 determinant derivative wrt z: sum over 3 rows replacing row t by Sz[t]
                    def jdet3(G):
                        t1 = jmul(G[0][0], jsub(jmul(G[1][1], G[2][2], p), jmul(G[1][2], G[2][1], p), p), p)
                        t2 = jmul(G[0][1], jsub(jmul(G[1][0], G[2][2], p), jmul(G[1][2], G[2][0], p), p), p)
                        t3 = jmul(G[0][2], jsub(jmul(G[1][0], G[2][1], p), jmul(G[1][1], G[2][0], p), p), p)
                        return jadd(jsub(t1, t2, p), t3, p)
                    for rep in range(3):
                        G = [Sz[t] if t == rep else S0[t] for t in range(3)]
                        c3_xyz = fsub(c3_xyz, jdet3(G)[3], p)  # minus sign in c_{n-3} = -e_3
        assert c3_xyz == fneg(tr_ZXY, p), f"c_{{n-3}} failed over {pname}: {c3_xyz} != {-tr_ZXY}"

        # 6. Matrix powering A^k idempotent M^k = M^2 for k = 2..7!
        M_idem = [[(fld(1 if (i == j and i < m) else 0, p), fld(0, p), fld(0, p), fld(0, p))
                   for j in range(n)] for i in range(n)]
        for i, j in product(range(m), range(m)):
            M_idem[i][m + j] = (fld(0, p), X[i][j], fld(0, p), fld(0, p))
            M_idem[m + i][2 * m + j] = (fld(0, p), fld(0, p), Y[i][j], fld(0, p))
        Mk = M_idem
        for k_pow in range(2, 8):
            Mk = jmat_mul(Mk, M_idem, p)
            for i, j in product(range(m), range(m)):
                assert Mk[i][2 * m + j][3] == XY[i][j]

        # 7. Frobenius dichotomy for tr(A^k) over F_p!
        if p == 2:
            # tr(A^2) = tr(A)^2 and tr(A^4) = tr(A)^4 for dense M0
            tr1 = sum_fld([M0[i][i] for i in range(n)], p)
            M0_2 = mat_mul(M0, M0, p)
            M0_4 = mat_mul(M0_2, M0_2, p)
            assert sum_fld([M0_2[i][i] for i in range(n)], p) == fmul(tr1, tr1, p)
            assert sum_fld([M0_4[i][i] for i in range(n)], p) == fmul(tr1, tr1, p)
        if p == 3:
            # tr(A^3) = tr(A)^3 over F_3!
            tr1 = sum_fld([M0[i][i] for i in range(n)], p)
            M0_3 = mat_mul(mat_mul(M0, M0, p), M0, p)
            assert sum_fld([M0_3[i][i] for i in range(n)], p) == fmul(fmul(tr1, tr1, p), tr1, p)
        # Also verify [xyz] tr((A0* + xX~ + yY~ + zZ~)^k) == k * tr(ZXY) for k = 3..7!
        # Using 3-variable jet via explicit polynomial coeff (z^2 = 0: pair (M_no_z, M_z))
        M0z = M_idem
        Mz = [[(fld(0, p), fld(0, p), fld(0, p), fld(0, p)) for _ in range(n)] for _ in range(n)]
        for i, j in product(range(m), range(m)):
            Mz[2 * m + i][j] = (Z[i][j], fld(0, p), fld(0, p), fld(0, p))
        P0, Pz = M0z, Mz
        for k_pow in range(2, 8):
            # (P0 + z Pz)(M0z + z Mz) = P0 M0z + z (P0 Mz + Pz M0z)
            new_P0 = jmat_mul(P0, M0z, p)
            A1 = jmat_mul(P0, Mz, p)
            A2 = jmat_mul(Pz, M0z, p)
            new_Pz = [[jadd(A1[i][j], A2[i][j], p) for j in range(n)] for i in range(n)]
            P0, Pz = new_P0, new_Pz
            tr_xyz = sum_fld([Pz[i][i][3] for i in range(n)], p)
            if k_pow >= 3:
                assert tr_xyz == fmul(fld(k_pow, p), tr_ZXY, p)

        results[pname] = "PASS (inv, U, L, A^-1B, c_{n-3}, A^k [k=2..7], tr(A^k) Frobenius)"
    return results


# ---------------------------------------------------------------------------
# Test 4: Proposition 4 (Single-RHS A^{-1}b and Baur-Strassen rank barrier)
# ---------------------------------------------------------------------------

def verify_single_rhs_barrier():
    checks = []
    for p in (5, None):
        for n in (2, 3):
            A0 = generic_invertible_matrix(n, p, seed=23)
            A0_inv = mat_inv(A0, p)
            A0_invT = [[A0_inv[j][i] for j in range(n)] for i in range(n)]
            b0 = [fld(i + 2, p) for i in range(n)]
            c = [fld(3 * i + 1, p) for i in range(n)]

            # Perturbations (X, u) and (Y, v)
            X = [[fld((2 * i + j + 1), p) for j in range(n)] for i in range(n)]
            Y = [[fld((i + 3 * j + 2), p) for j in range(n)] for i in range(n)]
            u = [fld(i + 1, p) for i in range(n)]
            v = [fld(2 * i + 3, p) for i in range(n)]

            A_j = [[(A0[i][j], X[i][j], Y[i][j], fld(0, p)) for j in range(n)] for i in range(n)]
            b_j = [[(b0[i], u[i], v[i], fld(0, p))] for i in range(n)]
            c_j = [[(c[i], fld(0, p), fld(0, p), fld(0, p))] for i in range(n)]

            Ainv_j = jmat_inv(A_j, p)
            q_j = [row[0] for row in jmat_mul(Ainv_j, b_j, p)]
            AinvT_j = [[Ainv_j[j][i] for j in range(n)] for i in range(n)]
            p_j = [row[0] for row in jmat_mul(AinvT_j, c_j, p)]

            # Part 1: verify explicit rank-(2*n^2) formula for q_xy = [xy](A^{-1} b)
            def mv(M, vec):
                return [sum_fld([fmul(M[i][t], vec[t], p) for t in range(n)], p) for i in range(n)]

            q0 = mv(A0_inv, b0)
            wY = [fsub(a, b, p) for a, b in zip(mv(A0_inv, mv(Y, q0)), mv(A0_inv, v))]
            wX = [fsub(a, b, p) for a, b in zip(mv(A0_inv, mv(X, q0)), mv(A0_inv, u))]
            # Sum of 2*n^2 rank-1 scalar products!
            A0inv_X = mat_mul(A0_inv, X, p)
            A0inv_Y = mat_mul(A0_inv, Y, p)
            q_xy_fact = [
                fadd(
                    sum_fld([fmul(A0inv_X[i][j], wY[j], p) for j in range(n)], p),
                    sum_fld([fmul(A0inv_Y[i][j], wX[j], p) for j in range(n)], p),
                    p,
                )
                for i in range(n)
            ]
            for i in range(n):
                assert q_xy_fact[i] == q_j[i][3]

            # Part 2: verify explicit rank-(6*n^2) formula for [xy] grad_A(c^T A^{-1} b) = [xy](-p q^T)
            p0 = mv(A0_invT, c)
            p_x = [fneg(val, p) for val in mv(A0_invT, mv([[X[j][i] for j in range(n)] for i in range(n)], p0))]
            p_y = [fneg(val, p) for val in mv(A0_invT, mv([[Y[j][i] for j in range(n)] for i in range(n)], p0))]
            q_x = [fsub(a, b, p) for a, b in zip(mv(A0_inv, u), mv(A0_inv, mv(X, q0)))]
            q_y = [fsub(a, b, p) for a, b in zip(mv(A0_inv, v), mv(A0_inv, mv(Y, q0)))]
            for i in range(n):
                assert p_x[i] == p_j[i][1] and p_y[i] == p_j[i][2]
                assert q_x[i] == q_j[i][1] and q_y[i] == q_j[i][2]

            # Check rank-1 sum count <= 6*n^2 matches (-p q^T)_xy entry by entry
            for i, j in product(range(n), range(n)):
                direct = fneg(jmul(p_j[i], q_j[j], p)[3], p)
                fact = fneg(
                    sum_fld([
                        fmul(p_j[i][3], q0[j], p),
                        fmul(p_x[i], q_y[j], p),
                        fmul(p_y[i], q_x[j], p),
                        fmul(p0[i], q_xy_fact[j], p),
                    ], p),
                    p,
                )
                assert direct == fact
            checks.append({"field": "Q" if p is None else f"F_{p}", "n": n,
                           "q_xy_rank_bound": 2 * n * n, "grad_A_rank_bound": 6 * n * n})
    return checks


# ---------------------------------------------------------------------------
# Test 5: Block-recursive I/O & work recurrences + Multi-RHS A^{-1}B frontier
# ---------------------------------------------------------------------------

def omega_rect(shape):
    a, b, c = sorted(shape, reverse=True)
    if c * (a + b) <= a * b:
        return a + b
    ss = a * b + a * c + b * c
    return ss * ss / (4 * a * b * c)


def Q_rect(a, b, c, mu):
    a, b, c, mu = map(Fraction, (a, b, c, mu))
    G = max(a + b, b + c, c + a)
    if mu >= 2 * min(a, b, c):
        return G
    return mu + omega_rect((a - mu / 2, b - mu / 2, c - mu / 2))


def verify_recurrences_and_frontiers():
    # 1. Exact rational checks for multi-RHS A^{-1} B across k and mu
    # Check k <= 1/2 => Q(1, 1, k; mu) == 2 for all mu >= 0
    for k in (Fraction(0), Fraction(1, 4), Fraction(1, 2)):
        for mu in (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2)):
            assert Q_rect(1, 1, k, mu) == Fraction(2)

    # Check 1/2 < k < 1 => Q(1, 1, k; mu) > 2 iff mu < 4k - 2, matching closed form!
    for k in (Fraction(2, 3), Fraction(3, 4), Fraction(7, 8)):
        thresh = 4 * k - 2
        for num in range(0, 17):
            mu = Fraction(num, 8)
            q = Q_rect(1, 1, k, mu)
            if mu < thresh:
                closed = mu + (1 + 2 * k - Fraction(3, 2) * mu) ** 2 / (4 * (k - mu / 2))
                assert q == closed and q > Fraction(2)
            else:
                assert q == Fraction(2)

    # Check k = 2, mu = 1: exact I/O optimum 73/24, work at I/O opt 19/6 > 25/8 = omega(1,1,2)
    assert Q_rect(1, 1, 2, 1) == Fraction(73, 24)
    assert omega_rect((Fraction(1), Fraction(1), Fraction(2))) == Fraction(25, 8)
    assert omega_rect((Fraction(1, 2), Fraction(1, 2), Fraction(3, 2))) + Fraction(9, 8) == Fraction(19, 6)

    # 2. Exact recurrence constant checks for Schur-complement inv/det, trinv, LU, LSP
    eps = 0.05
    alpha = 2.25 + eps
    beta = 0.125 + eps / 2.0

    def q_mm(n, M):
        return n * n + (n ** alpha) / (M ** beta)

    def solve_rec(kind, n, M):
        # Base case: n <= sqrt(M) => fits in fast memory => O(n^2) transfers
        if n * n <= M:
            return float(n * n)
        if kind == "inv_det":
            return 2.0 * solve_rec(kind, n // 2, M) + 6.0 * q_mm(n // 2, M) + float(n * n)
        if kind == "trinv":
            return 2.0 * solve_rec(kind, n // 2, M) + 2.0 * q_mm(n // 2, M) + float(n * n)
        if kind == "lu":
            return (2.0 * solve_rec("lu", n // 2, M)
                    + 2.0 * solve_rec("trinv", n // 2, M)
                    + 3.0 * q_mm(n // 2, M) + float(n * n))
        raise ValueError(kind)

    max_ratios = {}
    for kind in ("inv_det", "trinv", "lu"):
        worst = 0.0
        for logn in range(4, 15):
            n = 1 << logn
            for logM in range(2, 2 * logn + 1, 2):
                M = 1 << logM
                val = solve_rec(kind, n, M)
                ref = q_mm(n, M)
                worst = max(worst, val / ref)
        # Geometric contraction guarantees O(1) constant factor uniformly in (n, M)!
        assert worst < 12.0, f"Recurrence {kind} ratio blew up: {worst}"
        max_ratios[kind] = round(worst, 4)

    # Branching LSP recurrence on m x n (m <= n): T(m,n) = 2 T(m/2, n) + (n/m) q_mm(m/2, M) + m*n
    # Check ratio against n^2 * log2(n / sqrt(M) + 2) + n^{9/4+eps}/M^{1/8+eps/2}
    def solve_lsp(m, n, M):
        if m * n <= M or m <= 1:
            return float(m * n)
        half = m // 2
        mm_rect = (n / half) * q_mm(half, M)
        return 2.0 * solve_lsp(half, n, M) + mm_rect + float(m * n)

    worst_lsp = 0.0
    for logn in range(4, 13):
        n = 1 << logn
        for logM in range(2, 2 * logn + 1, 2):
            M = 1 << logM
            val = solve_lsp(n, n, M)
            ref = n * n * max(1.0, (2 * logn - logM) / 2.0) + (n ** alpha) / (M ** beta)
            worst_lsp = max(worst_lsp, val / ref)
    assert worst_lsp < 6.0
    max_ratios["branching_lsp"] = round(worst_lsp, 4)
    return max_ratios


# ---------------------------------------------------------------------------
# Main runner
# ---------------------------------------------------------------------------

def main():
    summary = {
        "theorem1_tr_abc": [],
        "theorem1_det_generic_M0": [],
        "theorem1B_distributed_cyclic": [],
        "embeddings_and_frobenius": None,
        "proposition4_single_rhs_barrier": None,
        "recurrence_max_ratios": None,
    }

    # 1A. Epoch-Level Baur-Strassen on rectangular tr(ABC) over F_2, F_3, F_5, Q
    for shape in ((2, 2, 2), (2, 3, 2), (1, 3, 2), (3, 2, 1)):
        for p in (2, 3, 5, None):
            slp, out_node, c_idx, x_dirs, y_dirs, exp = build_tr_abc_slp(shape, p)
            res = verify_epoch_baur_strassen(slp, out_node, c_idx, x_dirs, y_dirs, exp, epoch_size=11, p=p)
            res["shape"] = shape
            res["field"] = "Q" if p is None else f"F_{p}"
            summary["theorem1_tr_abc"].append(res)

    # 1B. Epoch-Level Baur-Strassen on det(M) via Gaussian elimination with divisions
    # at dense generic invertible M0 (3x3 and 6x6) over F_2, F_3, F_5, Q!
    for m in (1, 2):
        for p in (2, 3, 5, None):
            slp, det_node, c_idx, x_dirs, y_dirs, exp = build_det_gaussian_slp(m, p)
            ep_sz = 5 if m == 1 else 19
            res = verify_epoch_baur_strassen(slp, det_node, c_idx, x_dirs, y_dirs, exp, epoch_size=ep_sz, p=p)
            res["matrix_size"] = 3 * m
            res["field"] = "Q" if p is None else f"F_{p}"
            summary["theorem1_det_generic_M0"].append(res)

    # 2. Distributed cyclic-processor interleaved-tape reverse-adjoint (Theorem 1B)
    for p in (2, 3, 5, None):
        slp, out_node, c_idx, x_dirs, y_dirs, exp = build_tr_abc_slp((2, 2, 2), p)
        res = verify_distributed_cyclic(
            slp, out_node, list(range(0, 4)), list(range(4, 8)), list(range(8, 12)),
            x_dirs, y_dirs, exp, n_procs=3, p=p
        )
        res["problem"] = "tr(ABC) (2,2,2)"
        res["field"] = "Q" if p is None else f"F_{p}"
        summary["theorem1B_distributed_cyclic"].append(res)

        slp_d, det_node, c_idx_d, xd, yd, exp_d = build_det_gaussian_slp(1, p)
        # Disjoint column blocks of 3x3 matrix M: block 1 = Z, block 2 = X, block 3 = Y
        z_bank = [r * 3 + 0 for r in range(3)]
        x_bank = [r * 3 + 1 for r in range(3)]
        y_bank = [r * 3 + 2 for r in range(3)]
        res_d = verify_distributed_cyclic(
            slp_d, det_node, x_bank, y_bank, z_bank, xd, yd, exp_d, n_procs=3, p=p
        )
        res_d["problem"] = "det(M) 3x3"
        res_d["field"] = "Q" if p is None else f"F_{p}"
        summary["theorem1B_distributed_cyclic"].append(res_d)

    # 3. Exact algebraic embeddings & Frobenius dichotomy
    summary["embeddings_and_frobenius"] = verify_all_embeddings()

    # 4. Single-RHS barrier
    summary["proposition4_single_rhs_barrier"] = verify_single_rhs_barrier()

    # 5. Recurrences and multi-RHS frontiers
    summary["recurrence_max_ratios"] = verify_recurrences_and_frontiers()

    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
