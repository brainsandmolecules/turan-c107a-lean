#!/usr/bin/env python3
"""Standalone zero-float, zero-assert exact-integer verifier for Constant 107a
(Turan's tetrahedron density pi(K_4^(3)) <= B < [Cor2026]).

Pure Python 3 stdlib (int + Fraction only). Zero floats, zero asserts, zero `/`
true division, and zero external dependencies.
"""
from __future__ import annotations

import hashlib
import json
import sys
import time
from fractions import Fraction
from itertools import combinations as choose
from itertools import permutations, product
from math import comb
from pathlib import Path
from typing import Any

COR2026_BOUND = Fraction(13712639322115603, 24605275456776000)
TURAN_LOWER = Fraction(5, 9)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def require_exact_int(val: Any, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{name} must be an exact int, got {type(val).__name__}")
    return val


def colex(verts: range, k: int = 3) -> list[tuple[int, ...]]:
    return sorted(choose(verts, k), key=lambda t: t[::-1])


T = colex(range(7), 3)
E = colex(range(6), 2)
T6 = T[:20]
T5 = T[:10]
V = tuple(range(7))
A5 = list(permutations(range(5)))


def bit_table(bits: list[int]) -> list[int]:
    out = [0]
    for b in bits:
        out += [x | b for x in out]
    return out


def perm_table(pairs: list[tuple[int, ...]], p: tuple[int, ...]) -> list[int]:
    return bit_table([1 << pairs.index(tuple(sorted(p[v] for v in t))) for t in pairs])


def subbits(order: tuple[int, ...]) -> list[int]:
    return [T.index(tuple(sorted(order[v] for v in t))) for t in T[: comb(len(order), 3)]]


def take(m: int, bits: list[int]) -> int:
    acc = 0
    for i, b in enumerate(bits):
        if (m >> b) & 1:
            acc |= 1 << i
    return acc


def four_ok(m: int, n: int) -> bool:
    for four in choose(range(n), 4):
        if all((m >> T.index(t)) & 1 for t in choose(four, 3)):
            return False
    return True


def verify_lower_construction() -> None:
    """Verify Turan's 3-partite K_4^(3)-free construction gives density 5/9."""
    def tur(t: tuple[int, int, int]) -> bool:
        return len(set(t)) == 3 or any(t.count(i) == 2 and (i + 1) % 3 in t for i in range(3))

    count = sum(1 for t in product(range(3), repeat=3) if tur(t))
    require(Fraction(count, 27) == TURAN_LOWER, "Turan lower construction density != 5/9")
    for quad in product(range(3), repeat=4):
        hits = sum(1 for tri in choose(quad, 3) if tur(tri))
        require(hits <= 3, f"Turan construction contains K_4^(3) on {quad}")


def parse_and_build_tables(
    cert: dict[str, Any],
    *,
    claimed_peak: int | None = None,
    claimed_max_mask: int | None = None,
    claimed_bound: Fraction | None = None,
) -> tuple[
    int,
    int,
    int,
    int,
    int,
    dict[int, list[int | None]],
    list[tuple[list[int], list[int]] | None],
    list[int],
    list[tuple[int, ...]],
    dict[int, dict[int, tuple[int, int]]],
    list[tuple[int, list[list[int]], int, int]],
    int,
    int,
]:
    S = require_exact_int(cert.get("S"), "S")
    C = require_exact_int(cert.get("C"), "C")
    P = require_exact_int(cert.get("P"), "P")
    Q = require_exact_int(cert.get("Q"), "Q")
    require(S > 0 and C > 0 and P > 0 and Q > 0, "S, C, P, Q must be positive ints")

    D = 210 * 120 * S * S
    require(D % (105 * C * Q) == 0, "D must be divisible by 105 * C * Q")
    require(D % 35 == 0, "D must be divisible by 35")
    require(D % (5040 * S * S) == 0, "D must be divisible by 5040 * S * S")

    raw_w = cert.get("w")
    require(isinstance(raw_w, list) and len(raw_w) == 1024, "w must be a list of 1024 rows")
    w: list[tuple[int, ...]] = []
    for idx, row in enumerate(raw_w):
        require(isinstance(row, list) and len(row) == 5, f"w[{idx}] must have 5 entries")
        w.append(tuple(require_exact_int(v, f"w[{idx}][{j}]") for j, v in enumerate(row)))

    row_sums = [sum(row) for row in w]
    wmin = min(row_sums)
    wmax = max(row_sums)
    require(5 * C + wmin > 0, f"Positive slope enclosure violated: 5*C + wmin = {5 * C + wmin} <= 0")

    # Exact S_5-equivariance of degree-stationarity functional w(J, r)
    for p in A5:
        ptab = perm_table(T5, p)
        for i, j in enumerate(ptab):
            wi = w[i]
            wj = w[j]
            for a in range(5):
                require(wi[a] == wj[p[a]], f"w S_5-equivariance violated at mask={i}, a={a}, p={p}")

    # Fast-fail exact arithmetic bound consistency check before building 26 Gram tables
    if claimed_peak is not None and claimed_bound is not None:
        expected_bound = compute_exact_bound(claimed_peak, D, P, Q, C, wmin, wmax)
        require(
            expected_bound == claimed_bound,
            f"claimed_bound {claimed_bound} != computed bound {expected_bound} from claimed_peak",
        )
        require(
            TURAN_LOWER < claimed_bound < COR2026_BOUND,
            f"Bound {fmt_dec(claimed_bound)} does not strictly beat [Cor2026] {fmt_dec(COR2026_BOUND)}",
        )

    k_stat = D // (105 * C * Q)
    stat = [0] * 32768
    for r, row in enumerate(w):
        s = sum(row)
        for link in range(32):
            val = 0
            for a in range(5):
                if (link >> a) & 1:
                    val += row[a]
            stat[r | (link << 10)] = (Q * val - P * s) * k_stat

    raw_blocks_in = cert.get("blocks")
    require(isinstance(raw_blocks_in, list) and len(raw_blocks_in) > 0, "blocks must be non-empty list")

    small: dict[int, list[int | None]] = {1: [None] * 256, 3: [None] * (1 << 19)}
    left: list[tuple[list[int], list[int]] | None] = [None] * (1 << 20)
    links = {p: perm_table(E[:10], p) for p in A5}
    plain: dict[int, dict[int, tuple[int, int]]] = {1: {}, 3: {}, 5: {}}
    raw_blocks: list[tuple[int, list[list[int]], int, int]] = []
    parsed_blocks: list[tuple[int, int, int, int, int, list[int], list[list[int]], dict[int, int], dict[int, list[tuple[int, ...]]], list[tuple[int, ...]], list[list[int]]]] = []
    seen_types: set[tuple[int, int]] = set()

    # Pass 1: validate ALL block schemas, types, flags, bijective automorphisms, and disjointness
    for block_idx, blk in enumerate(raw_blocks_in):
        require(isinstance(blk, dict), f"block {block_idx} must be a dict")
        k = require_exact_int(blk.get("k"), f"block[{block_idx}].k")
        typ = require_exact_int(blk.get("typ"), f"block[{block_idx}].typ")
        flags_in = blk.get("flags")
        vec_in = blk.get("vec")
        require(k in (1, 3, 5), f"block[{block_idx}]: invalid root count k={k}")
        m = (7 + k) // 2
        l = comb(k, 3)
        f = comb(m, 3) - l
        require(0 <= typ < (1 << l) and four_ok(typ, k), f"block[{block_idx}]: invalid type {typ}")
        require((k, typ) not in seen_types, f"block[{block_idx}]: duplicate (k, typ)={(k, typ)}")
        seen_types.add((k, typ))

        require(isinstance(flags_in, list) and len(flags_in) > 0, f"block[{block_idx}].flags empty")
        n = len(flags_in)
        flags = [require_exact_int(fl, f"block[{block_idx}].flags[{i}]") for i, fl in enumerate(flags_in)]

        require(isinstance(vec_in, list) and len(vec_in) == n, f"block[{block_idx}].vec row mismatch")
        rank = len(vec_in[0]) if n > 0 and isinstance(vec_in[0], list) else -1
        require(rank > 0, f"block[{block_idx}].vec must have positive rank")
        vec: list[list[int]] = []
        for i, row in enumerate(vec_in):
            require(isinstance(row, list) and len(row) == rank, f"block[{block_idx}].vec[{i}] bad rank")
            vec.append([require_exact_int(x, f"block[{block_idx}].vec[{i}][{c}]") for c, x in enumerate(row)])

        index: dict[int, int] = {}
        for i, flag in enumerate(flags):
            require(0 <= flag < (1 << (l + f)), f"block[{block_idx}] flag {flag} out of range")
            require(flag % (1 << l) == typ, f"block[{block_idx}] flag {flag} mismatches type {typ}")
            require(four_ok(flag, m), f"block[{block_idx}] flag {flag} contains K_4^(3)")
            for suffix in permutations(range(k, m)):
                raw_code = take(flag, subbits(V[:k] + suffix))
                prev = index.setdefault(raw_code, i)
                require(prev == i, f"block[{block_idx}] duplicate/colliding flag {raw_code}")

        sets = {frozenset(t): 1 << j for j, t in enumerate(T[: l + f])}
        for i, flag in enumerate(flags):
            edges = [t for j, t in enumerate(T[: l + f]) if (flag >> j) & 1]
            for suffix in permutations(range(k, m)):
                order = V[:k] + suffix
                key = sum(sets[frozenset(order[j] for j in t)] for t in edges)
                prev_plain = plain[k].setdefault(key, (block_idx, i))
                require(prev_plain == (block_idx, i), f"block[{block_idx}] plain collision at {key}")
                require(index[key] == i, f"block[{block_idx}] index/plain mismatch at {key}")

        groups: dict[int, list[tuple[int, ...]]] = {}
        for p in permutations(range(k)):
            r = perm_table(T[:l], p)[typ]
            groups.setdefault(r, []).append(p)
        autos = groups[typ]
        action: list[list[int]] = []
        for p in autos:
            bits = subbits(p + V[k:m])
            act_row = [index[take(flag, bits)] for flag in flags]
            require(sorted(act_row) == list(range(n)), f"block[{block_idx}] non-bijective auto action")
            action.append(act_row)

        raw_blocks.append((rank, vec, typ, k))
        parsed_blocks.append((k, typ, m, l, f, flags, vec, index, groups, autos, action))

    # Fast-fail direct S_7 check on claimed_max_mask before expanding all 26 Gram matrices
    if claimed_max_mask is not None and claimed_peak is not None:
        require(
            0 <= claimed_max_mask < (1 << 35) and four_ok(claimed_max_mask, 7),
            "claimed_max_mask is not a valid K_4^(3)-free 7-vertex 3-graph",
        )
        d_terms = direct_eval(claimed_max_mask, S, C, P, Q, D, w, plain, raw_blocks)
        d_val = sum(d_terms) + claimed_max_mask.bit_count() * (D // 35)
        require(
            d_val == claimed_peak,
            f"claimed_max_mask exact value {d_val} != claimed_peak {claimed_peak}",
        )

    # Pass 2: materialize exact integer Gram matrices G = V V^T and symmetrized lookup tables
    for k, typ, m, l, f, flags, vec, index, groups, autos, action in parsed_blocks:
        n = len(flags)
        gram: list[list[int]] = []
        for i, a in enumerate(vec):
            gram.append([sum(x * y for x, y in zip(a, b)) for b in vec[: i + 1]])

        require(120 % len(autos) == 0, f"120 not divisible by |Aut(typ)|={len(autos)}")
        factor = ({1: 3, 3: 2, 5: 1}[k]) * (120 // len(autos))
        rmap = [min(range(len(autos)), key=lambda a: action[a][i]) for i in range(n)]
        rows: dict[int, list[int]] = {}
        for i in range(n):
            if action[rmap[i]][i] != i:
                continue
            row_vals = [0] * (1 << f)
            for raw_code, j in index.items():
                total = 0
                for act in action:
                    x, y = act[i], act[j]
                    total += gram[x][y] if x >= y else gram[y][x]
                row_vals[raw_code >> l] = total * factor
            rows[i] = row_vals
        del gram

        if k == 5:
            for r, choices in groups.items():
                inv = tuple(choices[0].index(i) for i in range(k))
                for x, u in enumerate(links[inv]):
                    fi = index.get(typ | (u << 10))
                    if fi is None:
                        continue
                    a = rmap[fi]
                    p = autos[a]
                    trans = links[tuple(p.index(inv[j]) for j in range(k))]
                    slot = r | (x << 10)
                    require(left[slot] is None, f"k=5 left slot collision at {slot}")
                    left[slot] = (rows[action[a][fi]], trans)
        else:
            for raw_code, fi in index.items():
                a = rmap[fi]
                row_vals = rows[action[a][fi]]
                bits = subbits(autos[a] + V[k:m])
                for other in index:
                    j = take(other, bits) >> l
                    slot = raw_code | ((other >> l) << (l + f))
                    require(small[k][slot] is None, f"k={k} small slot collision at {slot}")
                    small[k][slot] = row_vals[j]

    return S, C, P, Q, D, small, left, stat, w, plain, raw_blocks, wmin, wmax


def projected(bits: list[int], start: int, n: int) -> list[int]:
    masks = [0] * n
    for j, b in enumerate(bits):
        if start <= b < start + n:
            masks[b - start] |= 1 << j
    return masks


def split_bits(bits: list[int]) -> tuple[list[int], list[int]]:
    part = projected(bits, 20, 15)
    return bits, bit_table(part)


def base_mask(bits: list[int], b: int) -> int:
    acc = 0
    for j, v in enumerate(bits):
        if v < 20 and ((b >> v) & 1):
            acc |= 1 << j
    return acc


def build_plans() -> tuple[dict[int, list[tuple[list[int], list[int]]]], list[tuple[tuple[list[int], list[int]], tuple[list[int], list[int]], tuple[list[int], list[int]]]]]:
    common: dict[int, list[tuple[list[int], list[int]]]] = {1: [], 3: []}
    pairs = []
    for k in (1, 3):
        q = (7 - k) // 2
        for roots in choose(V, k):
            rest = tuple(v for v in V if v not in roots)
            for x in choose(rest, q):
                y = tuple(v for v in rest if v not in x)
                if x < y:
                    bits = subbits(roots + x) + subbits(roots + y)[comb(k, 3) :]
                    common[k].append(split_bits(bits))
    for x, y in choose(V, 2):
        r = tuple(v for v in V if v != x and v != y)
        common_edges = [T.index(tuple(sorted((v, x, y)))) for v in r]
        pairs.append(
            (
                split_bits(subbits(r + (x,))),
                split_bits(subbits(r + (y,))[10:]),
                split_bits(subbits(r) + common_edges),
            )
        )
    require((len(common[1]), len(common[3]), len(pairs)) == (70, 105, 21), "Unexpected plan counts")
    return common, pairs


def specialize(pl: Any, b: int) -> tuple[list[tuple[int, list[int]]], list[tuple[int, list[int]]], list[tuple[int, list[int], int, list[int], int, list[int]]]]:
    common, pairs = pl
    s1 = [(base_mask(bits, b), t) for bits, t in common[1]]
    s3 = [(base_mask(bits, b), t) for bits, t in common[3]]
    big = [(base_mask(i, b), u, base_mask(j, b), v, base_mask(a, b), w) for (i, u), (j, v), (a, w) in pairs]
    return s1, s3, big


def fast_eval(
    link: int,
    plan: Any,
    small: dict[int, list[int | None]],
    left: list[tuple[list[int], list[int]] | None],
    stat: list[int],
) -> tuple[int, int, int, int]:
    one, three, five = plan
    t1 = small[1]
    a = 0
    for i, u in one:
        v = t1[i | u[link]]
        if v is None:
            raise ValueError("Missing k=1 flag lookup entry")
        a += v
    t3 = small[3]
    b = 0
    for i, u in three:
        v = t3[i | u[link]]
        if v is None:
            raise ValueError("Missing k=3 flag lookup entry")
        b += v
    c = 0
    d = 0
    for i, u, j, v, r, w_tab in five:
        item = left[i | u[link]]
        if item is None:
            raise ValueError("Missing k=5 flag lookup entry")
        row, trans = item
        c += row[trans[j | v[link]]]
        d += stat[r | w_tab[link]]
    return a, b, 10 * c, d


def pair_map(p: tuple[int, ...]) -> tuple[list[int], list[int]]:
    masks = [1 << E.index(tuple(sorted((p[i], p[j])))) for i, j in E]
    return bit_table(masks[:8]), bit_table(masks[8:])


def build_catalogue() -> tuple[list[int], list[tuple[int, list[tuple[list[int], list[int]]]] | None], list[tuple[list[int], list[int]]]]:
    cat = [0] * (1 << 20)
    reps: list[tuple[int, list[tuple[list[int], list[int]]]] | None] = [None]
    perms = list(permutations(range(6)))
    pmaps = [pair_map(p) for p in perms]
    inverses = [perms.index(tuple(p.index(i) for i in range(6))) for p in perms]
    fours = [sum(1 << T.index(t) for t in choose(f, 3)) for f in choose(range(6), 4)]
    actions = [subbits(p) for p in perms]
    for b in range(1 << 20):
        if cat[b] or any((b & q) == q for q in fours):
            continue
        aut = []
        idx = len(reps)
        require(idx < 1024, "6-vertex class index overflow")
        for num, positions in enumerate(actions):
            h = take(b, positions)
            if not cat[h]:
                cat[h] = idx + (num << 10)
            require(cat[h] % 1024 == idx, "6-vertex orbit collision")
            if h == b:
                aut.append(pmaps[inverses[num]])
        reps.append((b, aut))
    require(len(reps) == 965, f"Expected 964 6-vertex K_4^(3)-free classes, got {len(reps) - 1}")
    total_labelled_6 = sum(720 // len(aut) for item in reps[1:] if item is not None for _, aut in [item])
    nonzero_cat = sum(1 for x in cat if x)
    require(total_labelled_6 == nonzero_cat, "6-vertex Burnside labelled count mismatch")
    return cat, reps, pmaps


def triangle_masks() -> list[int]:
    tri = [sum(1 << E.index(p) for p in choose(t, 2)) for t in T6]
    return [sum(1 << j for j, q in enumerate(tri) if (link & q) == q) for link in range(32768)]


def deletions() -> list[tuple[tuple[list[int], list[int]], tuple[list[int], list[int]]]]:
    ans = []
    for v in range(6):
        order = tuple(i for i in V if i != v)
        edges = subbits(order)
        links = [T.index(tuple(sorted((order[i], order[j], v)))) for i, j in E]
        ans.append((split_bits(edges), split_bits(links)))
    return ans


def representatives(
    cat: list[int],
    reps: list[tuple[int, list[tuple[list[int], list[int]]]] | None],
    pmaps: list[tuple[list[int], list[int]]],
):
    bad = triangle_masks()
    ds = deletions()
    labelled = 0
    mass = 0
    count = 0
    for idx in range(1, len(reps)):
        item = reps[idx]
        if item is None:
            raise ValueError("Missing 6-vertex representative")
        b, aut = item
        info = [(base_mask(i, b), u, base_mask(j, b), v) for (i, u), (j, v) in ds]
        best = [65535] * 32768
        valid = 0
        for h, forbidden in enumerate(bad):
            if b & forbidden:
                continue
            valid += 1
            if best[h] != 65535:
                continue
            num = 0
            lo = h & 255
            hi = h >> 8
            for u, v in aut:
                t = u[lo] | v[hi]
                best[t] = h
                if t == h:
                    num += 1
            ties = 1
            smaller = False
            for i, u, j, v in info:
                raw = cat[i | u[h]]
                require(raw != 0, "Invalid deletion outside K_4^(3)-free 6-vertex catalogue")
                other = raw & 1023
                if other < idx:
                    smaller = True
                    break
                if other == idx:
                    x = j | v[h]
                    l_tab, r_tab = pmaps[raw >> 10]
                    z = l_tab[x & 255] | r_tab[x >> 8]
                    if best[z] < h:
                        smaller = True
                        break
                    if best[z] == h:
                        ties += 1
            if not smaller:
                require(5040 % (num * ties) == 0, "Orbit stabilizer divisibility failed")
                mass += 5040 // (num * ties)
                count += 1
                yield b, h
        labelled += valid * (720 // len(aut))
    require(mass == labelled == 6328684392 and count == 1295600,
            f"7-vertex catalogue count mismatch: count={count}, mass={mass}, labelled={labelled}")


def direct_eval(
    h: int,
    S: int,
    C: int,
    P: int,
    Q: int,
    D: int,
    w: list[tuple[int, ...]],
    plain: dict[int, dict[int, tuple[int, int]]],
    raw_blocks: list[tuple[int, list[list[int]], int, int]],
) -> tuple[int, int, int, int]:
    """Independent brute-force S_7 averaging directly from raw integer factor vectors."""
    edges = {frozenset(t) for j, t in enumerate(T) if (h >> j) & 1}

    def code(order: tuple[int, ...]) -> int:
        return sum(
            1 << j
            for j, t in enumerate(T[: comb(len(order), 3)])
            if frozenset(order[i] for i in t) in edges
        )

    total = [0, 0, 0, 0]
    cache: dict[tuple[int, int, int], int] = {}
    multiplicity: list[int] = []
    for _, _, typ, k in raw_blocks:
        labelled = set()
        for perm in permutations(range(k)):
            labelled.add(
                frozenset(
                    frozenset(perm[j] for j in t)
                    for i, t in enumerate(T[: comb(k, 3)])
                    if (typ >> i) & 1
                )
            )
        multiplicity.append(len(labelled))

    for p in permutations(V):
        for k in (1, 3, 5):
            m = (7 + k) // 2
            f_code = code(p[:m])
            g_code = code(p[:k] + p[m:])
            ck = (k, f_code, g_code)
            dot = cache.get(ck)
            if dot is None:
                x = plain[k].get(f_code)
                y = plain[k].get(g_code)
                dot = 0
                if x is not None and y is not None and x[0] == y[0]:
                    _, vec, _, _ = raw_blocks[x[0]]
                    a_vec = vec[x[1]]
                    b_vec = vec[y[1]]
                    dot = multiplicity[x[0]] * sum(u * v for u, v in zip(a_vec, b_vec))
                cache[ck] = dot
            total[k // 2] += dot
        present = 1 if frozenset((p[0], p[5], p[6])) in edges else 0
        total[3] += w[code(p[:5])][0] * (Q * present - P)

    f_gram = D // (5040 * S * S)
    k_stat = D // (105 * C * Q)
    stat_num = total[3] * k_stat
    require(stat_num % 48 == 0, f"Direct S_7 stationarity sum not divisible by 48: {stat_num}")
    return (
        total[0] * f_gram,
        total[1] * f_gram,
        total[2] * f_gram,
        stat_num // 48,
    )


def compute_exact_bound(peak: int, D: int, P: int, Q: int, C: int, wmin: int, wmax: int) -> Fraction:
    """Exact rational bound B = P/Q + (peak/D - P/Q) / (1 + (wmin or wmax)/(5*C)), zero `/`."""
    gap_num = peak * Q - P * D
    gap_den = D * Q
    slope_num = 5 * C + (wmin if gap_num >= 0 else wmax)
    slope_den = 5 * C
    require(slope_num > 0, f"Non-positive slope numerator: {slope_num}")
    return Fraction(P, Q) + Fraction(gap_num * slope_den, gap_den * slope_num)


def fmt_dec(frac: Fraction) -> str:
    scale = 10**12
    v = (frac.numerator * scale) // frac.denominator
    return f"{v // scale}.{v % scale:012d}"


def verify_certificate(cert_path: Path) -> dict[str, Any]:
    t0 = time.monotonic()
    raw_bytes = cert_path.read_bytes()
    cert_sha = hashlib.sha256(raw_bytes).hexdigest()
    cert = json.loads(raw_bytes.decode("utf-8"))
    require(isinstance(cert, dict), "Certificate root must be a JSON object")

    claimed_peak = require_exact_int(cert.get("claimed_peak"), "claimed_peak")
    claimed_max_mask = require_exact_int(cert.get("claimed_max_mask"), "claimed_max_mask")
    claimed_bound_num = require_exact_int(cert.get("claimed_bound_num"), "claimed_bound_num")
    claimed_bound_den = require_exact_int(cert.get("claimed_bound_den"), "claimed_bound_den")
    require(claimed_bound_den > 0, "claimed_bound_den must be positive")
    claimed_bound = Fraction(claimed_bound_num, claimed_bound_den)

    verify_lower_construction()
    S, C, P, Q, D, small, left, stat, w, plain, raw_blocks, wmin, wmax = parse_and_build_tables(
        cert,
        claimed_peak=claimed_peak,
        claimed_max_mask=claimed_max_mask,
        claimed_bound=claimed_bound,
    )

    # Full 1,295,600-class exhaustive exact integer scan
    pl = build_plans()
    cat, reps, pmaps = build_catalogue()
    require(
        all(bool(entry) == (item is not None) for entry, item in zip(cat, left)),
        "5-root left lookup table does not cover exact 6-vertex K_4^(3)-free catalogue",
    )

    peak: int | None = None
    best_mask = 0
    prev = -1
    plan = None
    samples: dict[int, tuple[int, int, int, int]] = {}
    maxima: dict[int, tuple[int, int, tuple[int, int, int, int]]] = {}
    d_edge = D // 35

    for i, (b, link) in enumerate(representatives(cat, reps, pmaps)):
        if prev != b:
            prev = b
            plan = specialize(pl, b)
        terms = fast_eval(link, plan, small, left, stat)
        m = b.bit_count() + link.bit_count()
        val = terms[0] + terms[1] + terms[2] + terms[3] + m * d_edge
        h = b | (link << 20)
        if val > claimed_peak:
            raise ValueError(
                f"Certificate VIOLATED at class {i} (mask={h}): exact val={val} > claimed_peak={claimed_peak}"
            )
        if peak is None or val > peak:
            peak = val
            best_mask = h
        if i % 64777 == 0:
            samples[h] = terms
        if m not in maxima or val > maxima[m][0]:
            maxima[m] = (val, h, terms)

    require(peak == claimed_peak, f"Exhaustive peak {peak} != claimed_peak {claimed_peak}")

    # Independent brute-force S_7 cross-check on all edge-count maxima + samples
    for _, h, terms in maxima.values():
        samples[h] = terms
    for h, terms in samples.items():
        chk = direct_eval(h, S, C, P, Q, D, w, plain, raw_blocks)
        require(terms == chk, f"Independent S_7 direct() mismatch on mask {h}: {terms} != {chk}")

    bound = compute_exact_bound(peak, D, P, Q, C, wmin, wmax)
    require(bound == claimed_bound and TURAN_LOWER < bound < COR2026_BOUND, "Final bound check failed")

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    return {
        "VALID": True,
        "problem": "107a",
        "cert_sha256": cert_sha,
        "classes_checked": 1295600,
        "labelled_graphs": 6328684392,
        "independent_direct_checks": len(samples),
        "peak": peak,
        "D": D,
        "best_mask": best_mask,
        "P": P,
        "Q": Q,
        "wmin": wmin,
        "wmax": wmax,
        "bound_num": bound.numerator,
        "bound_den": bound.denominator,
        "bound_decimal_floor": fmt_dec(bound),
        "beats_cor2026": True,
        "cor2026_decimal_floor": fmt_dec(COR2026_BOUND),
        "elapsed_ms": elapsed_ms,
    }


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(json.dumps({"VALID": False, "error": "Usage: verify_107a.py <cert.json>"}))
        return 2
    try:
        res = verify_certificate(Path(argv[1]))
    except Exception as exc:
        print(json.dumps({"VALID": False, "error": str(exc)}))
        return 1
    print(json.dumps(res))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
