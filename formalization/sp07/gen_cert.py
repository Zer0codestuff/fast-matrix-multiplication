#!/usr/bin/env python3
"""Generate 64 pure-kernel Lean 4 certificate chunk modules (zero native_decide, zero sorry).

Reads P and Q from the verified SP-07 checker and produces:
  Sp07/CertChunks/Chunk00.lean .. Sp07/CertChunks/Chunk63.lean
  Sp07/CertChunks/All.lean
Each chunk proves `checkChunk initStateXX rowsXX = some endStateXX := by rfl`.
"""
import importlib.util
import os
from fractions import Fraction as F
from math import factorial

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
VERIFY_PY = os.path.join(
    REPO_ROOT, "results", "normal-spectral-matching-below-one-point-four-nine", "verify.py"
)
OUT_DIR = os.path.join(HERE, "Sp07", "CertChunks")
NUM_CHUNKS = 64

H, T, N = 48, 900, 43200
assert N % NUM_CHUNKS == 0
CHUNK_SIZE = N // NUM_CHUNKS  # 675 rows per chunk

S = 10**11
R = 392
B = 10**30
K = 10**12
W = 10**6
GS = 10**14
GS_OVER_K = GS // K
D = F(100000, 148999)
EPS = F(1151, 1000000)

c = [0, 0, -288, -147, -1305, 1305]
d = [0, 0, -288, -429, -1746, -6525, 6525]
deg = 17
assert H**deg * factorial(deg) > B


def series(start):
    return sum(F((-1) ** (j // 2), H**j * factorial(j)) for j in range(start, deg, 2))


co = int(B * series(0))
si = int(B * series(1))
assert co == 999782993960168881824775080674
assert si == 20831826325142814170106964020

spec = importlib.util.spec_from_file_location("v", VERIFY_PY)
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
p_list = list(map(int, v.P.split()))
q_list = list(map(int, v.Q.split()))
assert len(p_list) == N and len(q_list) == N - 1


def fmt_int(x: int) -> str:
    return f"({x})" if x < 0 else str(x)


def fmt_state(st: dict) -> str:
    return (
        "{\n"
        f"  idx := {st['idx']}\n"
        f"  prevQ := {fmt_int(st['prevQ'])}\n"
        f"  prevA := {fmt_int(st['prevA'])}\n"
        f"  prevB := {fmt_int(st['prevB'])}\n"
        f"  prevG := {fmt_int(st['prevG'])}\n"
        f"  prevX := {fmt_int(st['prevX'])}\n"
        f"  prevY := {fmt_int(st['prevY'])}\n"
        f"  prevF := {fmt_int(st['prevF'])}\n"
        f"  prevC := {fmt_int(st['prevC'])}\n"
        f"  qFirst := {fmt_int(st['qFirst'])}\n"
        f"  qLast := {fmt_int(st['qLast'])}\n"
        f"  sumP := {fmt_int(st['sumP'])}\n"
        f"  sumMinP := {fmt_int(st['sumMinP'])}\n"
        f"  sumQ := {fmt_int(st['sumQ'])}\n"
        f"  sumVar := {fmt_int(st['sumVar'])}\n"
        f"  sumUpos := {fmt_int(st['sumUpos'])}\n"
        f"  uNeg := {fmt_int(st['uNeg'])}\n"
        "}"
    )


def main():
    os.makedirs(OUT_DIR, exist_ok=True)
    st = {
        "idx": 0,
        "prevQ": 0,
        "prevA": 0,
        "prevB": 0,
        "prevG": 0,
        "prevX": B,
        "prevY": 0,
        "prevF": K,
        "prevC": 0,
        "qFirst": 0,
        "qLast": 0,
        "sumP": 0,
        "sumMinP": 0,
        "sumQ": 0,
        "sumVar": 0,
        "sumUpos": 0,
        "uNeg": 0,
    }
    rows = []
    chunk_states = [dict(st)]
    for i in range(N):
        pi = p_list[i]
        qi = q_list[i] if i + 1 < N else 0
        left = st["prevQ"]
        right = qi
        lq = qi if i == 0 else left
        rq = qi if i + 1 < N else left
        dang = (6 * i * i + 4 * i + 1) * rq + (6 * i * i + 8 * i + 3) * lq
        Ai = (12 * W * lq * rq) // dang
        assert Ai * dang <= 12 * W * lq * rq

        diag = (pi + left + right) * W
        if i == 0:
            ai = diag + Ai
            assert ai <= diag + Ai
        else:
            ai = diag + Ai - ((W * left) ** 2 + st["prevA"] - 1) // st["prevA"]
            assert ai * st["prevA"] + (W * left) ** 2 <= (diag + Ai) * st["prevA"]
        assert ai > 0

        if i == 0:
            bi = diag
            assert bi <= diag
        else:
            bp = st["prevB"]
            if bp > 0:
                bi = diag - ((W * left) ** 2 + bp - 1) // bp
                assert bi * bp + (W * left) ** 2 <= diag * bp
            else:
                bn = -bp
                bi = diag + ((W * left) ** 2) // bn
                assert bi * bn - (W * left) ** 2 <= diag * bn
        if i == 117:
            assert bi < 0
        else:
            assert bi > 0

        # Rotation step for right endpoint m = i + 1
        m = i + 1
        rx = co * st["prevX"] - si * st["prevY"]
        ry = si * st["prevX"] + co * st["prevY"]
        xi = rx // B
        yi = ry // B
        assert B * xi <= rx < B * (xi + 1)
        assert B * yi <= ry < B * (yi + 1)

        topF = (
            (-288 * H**2) * m**3 * xi
            + (-147 * H**3) * m**2 * yi
            + (-1305 * H**4) * m * xi
            + (1305 * H**5) * yi
        )
        denF = 125 * B * m**5
        Fi = (K * topF) // denF
        assert denF * Fi <= K * topF < denF * (Fi + 1)

        topC = (
            (-288 * H**2) * m**4 * yi
            + (-429 * H**3) * m**3 * xi
            + (-1746 * H**4) * m**2 * yi
            + (-6525 * H**5) * m * xi
            + (6525 * H**6) * yi
        )
        denC = 125 * B * m**6
        Ci = (K * topC) // denC
        assert denC * Ci <= K * topC < denC * (Ci + 1)

        wt = st["prevF"] - Fi
        base = wt * GS_OVER_K
        if i == 0:
            gi = base
        else:
            bp = st["prevB"]
            num = W * left * st["prevG"]
            if bp > 0:
                add = (num + bp // 2) // bp
            else:
                bn = -bp
                add = -((num + bn // 2) // bn)
            gi = base + add
            diff = (gi - base) * bp - num
            absB = abs(bp)
            assert -absB <= 2 * diff <= absB

        g2 = gi * gi
        if i == 117:
            ui = g2 // (-bi)
            assert ui * (-bi) <= g2
        else:
            ui = (g2 + bi - 1) // bi
            assert g2 <= ui * bi

        rows.append((pi, qi, Ai, ai, bi, gi, ui, xi, yi, Fi, Ci))
        st = {
            "idx": i + 1,
            "prevQ": qi,
            "prevA": ai,
            "prevB": bi,
            "prevG": gi,
            "prevX": xi,
            "prevY": yi,
            "prevF": Fi,
            "prevC": Ci,
            "qFirst": qi if i == 0 else st["qFirst"],
            "qLast": qi if i == N - 2 else st["qLast"],
            "sumP": st["sumP"] + pi,
            "sumMinP": st["sumMinP"] + (pi if pi < 0 else 0),
            "sumQ": st["sumQ"] + qi,
            "sumVar": st["sumVar"] + abs(Ci - st["prevC"]),
            "sumUpos": st["sumUpos"] if i == 117 else st["sumUpos"] + ui,
            "uNeg": ui if i == 117 else st["uNeg"],
        }
        if (i + 1) % CHUNK_SIZE == 0:
            chunk_states.append(dict(st))

    # Final global sanity checks
    assert st["idx"] == N
    assert GS * GS + R * S * W * (st["sumUpos"] - st["uNeg"]) < 0
    tv = F(st["sumVar"] + 4 * N, K) + F(10, H)
    err_tot = F(1, 10**5) + F(1102, 10**6) + (D * F(1, H * H) / 8) * tv + F(4 * N, K) + F(N, 2 * GS)
    assert err_tot < EPS
    gap = -F(st["sumP"], S) - R * EPS**2 - D**2 * F(
        12 * st["sumQ"] + 6 * (st["qFirst"] + st["qLast"]) - st["sumMinP"], 12 * S * H**2
    )
    assert gap > F(8, 10**6)
    print(f"Verified all {N} rows: gap={float(gap):.9f}, slack={float(EPS - err_tot):.9f}")
    print(f"finalState: sumP={st['sumP']}, sumMinP={st['sumMinP']}, sumQ={st['sumQ']}, sumVar={st['sumVar']}, qFirst={st['qFirst']}, qLast={st['qLast']}, sumUpos={st['sumUpos']}, uNeg={st['uNeg']}")

    # Write 64 chunk files, each split into 15 sub-lists of 45 rows (well below maxRecDepth = 512)
    SUB_COUNT = 15
    assert CHUNK_SIZE % SUB_COUNT == 0
    SUB_SIZE = CHUNK_SIZE // SUB_COUNT  # 45 rows per sub-list

    # Also track sub-chunk states
    sub_states = [dict(chunk_states[0])]
    st_replay = dict(chunk_states[0])
    # Recompute exact sub-chunk states cleanly from rows (fast!)
    for idx_r, (pi, qi, Ai, ai, bi, gi, ui, xi, yi, Fi, Ci) in enumerate(rows):
        st_replay = {
            "idx": idx_r + 1,
            "prevQ": qi,
            "prevA": ai,
            "prevB": bi,
            "prevG": gi,
            "prevX": xi,
            "prevY": yi,
            "prevF": Fi,
            "prevC": Ci,
            "qFirst": qi if idx_r == 0 else st_replay["qFirst"],
            "qLast": qi if idx_r == N - 2 else st_replay["qLast"],
            "sumP": st_replay["sumP"] + pi,
            "sumMinP": st_replay["sumMinP"] + (pi if pi < 0 else 0),
            "sumQ": st_replay["sumQ"] + qi,
            "sumVar": st_replay["sumVar"] + abs(Ci - st_replay["prevC"]),
            "sumUpos": st_replay["sumUpos"] if idx_r == 117 else st_replay["sumUpos"] + ui,
            "uNeg": ui if idx_r == 117 else st_replay["uNeg"],
        }
        if (idx_r + 1) % SUB_SIZE == 0:
            sub_states.append(dict(st_replay))

    for cidx in range(NUM_CHUNKS):
        st_in = chunk_states[cidx]
        st_out = chunk_states[cidx + 1]
        lines = [
            "import Sp07.CertCheck",
            "",
            "namespace Sp07.Cert",
            "",
            f"def state_{cidx:02d} : CertState :=",
            fmt_state(st_in),
            "",
        ]
        if cidx == NUM_CHUNKS - 1:
            lines.extend([
                f"def state_{NUM_CHUNKS:02d} : CertState :=",
                fmt_state(st_out),
                "",
            ])
        else:
            lines.extend([
                f"def end_{cidx:02d} : CertState :=",
                fmt_state(st_out),
                "",
            ])
        # Define all intermediate sub-states BEFORE any subCheck references them!
        for sidx in range(1, SUB_COUNT):
            g_sub = cidx * SUB_COUNT + sidx
            lines.extend([
                f"private def subSt_{cidx:02d}_{sidx} : CertState :=",
                fmt_state(sub_states[g_sub]),
                "",
            ])
        for sidx in range(SUB_COUNT):
            g_sub = cidx * SUB_COUNT + sidx
            slo = g_sub * SUB_SIZE
            shi = slo + SUB_SIZE
            sub_rows = rows[slo:shi]
            lines.append(f"private def subRows_{cidx:02d}_{sidx} : List CertRow := [")
            for ridx, r in enumerate(sub_rows):
                comma = "," if ridx + 1 < len(sub_rows) else ""
                vals = ", ".join(fmt_int(val) for val in r)
                lines.append(f"  ⟨{vals}⟩{comma}")
            lines.append("]")
            lines.append("")
            in_name = f"state_{cidx:02d}" if sidx == 0 else f"subSt_{cidx:02d}_{sidx}"
            if sidx + 1 < SUB_COUNT:
                out_name = f"subSt_{cidx:02d}_{sidx+1}"
            else:
                out_name = f"state_{NUM_CHUNKS:02d}" if cidx == NUM_CHUNKS - 1 else f"end_{cidx:02d}"
            lines.append(
                f"private theorem subCheck_{cidx:02d}_{sidx} : checkChunk {in_name} subRows_{cidx:02d}_{sidx} = some {out_name} := by rfl"
            )
            lines.append("")
        out_chunk = f"state_{NUM_CHUNKS:02d}" if cidx == NUM_CHUNKS - 1 else f"end_{cidx:02d}"
        lines.append(f"def rows_{cidx:02d} : List CertRow :=")
        lines.append("  " + " ++ ".join(f"subRows_{cidx:02d}_{s}" for s in range(SUB_COUNT)))
        lines.append("")
        lines.append(f"theorem check_{cidx:02d} : checkChunk state_{cidx:02d} rows_{cidx:02d} = some {out_chunk} := by")
        lines.append(f"  unfold rows_{cidx:02d}")
        lines.append(f"  have h0 := subCheck_{cidx:02d}_0")
        for sidx in range(1, SUB_COUNT):
            lines.append(f"  have h{sidx} := checkChunk_append_eq h{sidx-1} subCheck_{cidx:02d}_{sidx}")
        lines.append(f"  exact h{SUB_COUNT-1}")
        lines.append("")
        lines.append("end Sp07.Cert")
        lines.append("")
        path = os.path.join(OUT_DIR, f"Chunk{cidx:02d}.lean")
        with open(path, "w") as f:
            f.write("\n".join(lines))

    # Write aggregator All.lean chaining all 64 chunks in O(64) steps (left-associative ++)
    all_lines = ["import Sp07.CertCheck"]
    for cidx in range(NUM_CHUNKS):
        all_lines.append(f"import Sp07.CertChunks.Chunk{cidx:02d}")
    all_lines.extend([
        "",
        "namespace Sp07.Cert",
        "",
        "def allRows : List CertRow :=",
        "  " + " ++ ".join(f"rows_{cidx:02d}" for cidx in range(NUM_CHUNKS)),
        "",
        f"abbrev finalState : CertState := state_{NUM_CHUNKS:02d}",
        "",
        "theorem check_allRows : checkChunk initState allRows = some finalState := by",
        "  unfold allRows",
        "  have h0 : initState = state_00 := rfl",
        "  rw [h0]",
        "  have c0 := check_00",
    ])
    for cidx in range(1, NUM_CHUNKS):
        all_lines.append(
            f"  have c{cidx} := checkChunk_append_eq c{cidx-1} (show checkChunk end_{cidx-1:02d} rows_{cidx:02d} = some {'finalState' if cidx == NUM_CHUNKS - 1 else f'end_{cidx:02d}'} from check_{cidx:02d})"
        )
    all_lines.extend([
        f"  exact c{NUM_CHUNKS-1}",
        "",
        "end Sp07.Cert",
        "",
    ])
    with open(os.path.join(OUT_DIR, "All.lean"), "w") as f:
        f.write("\n".join(all_lines))
    print(f"Wrote {NUM_CHUNKS} chunk modules + All.lean to {OUT_DIR}")


if __name__ == "__main__":
    main()
