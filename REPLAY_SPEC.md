# Clean-Room Replay Specification — Constant 107a ($\pi(K_4^{(3)}) < 0.557300606$)

This standalone document specifies the exact file format, SHA-256 anchor, vertex/triple bit encoding, and exact integer inequalities required to independently verify the `[Kamieth2026-107a]` upper bound **without reading or running `certificate/verify_107a.py`**.

---

## 1. Immutable Anchors

- **Zenodo archive (`v1.0.0`, exact certificate & Lean proof):** [doi:10.5281/zenodo.25665532](https://doi.org/10.5281/zenodo.25665532)
- **Certificate file:** `certificate/cert_107a.json` (`11,242,103` bytes), SHA-256:
  `e40ffb4260c8bd32a1ac4018dd8311f4be4e41da66a72d3ab5fc937ce5080480`
- **Reference verifier (do not need to read for clean-room replay):** `certificate/verify_107a.py` (`26,807` bytes), SHA-256:
  `446c2e949b6e3b214296dfe4d5d66cae5765eee91915af0f77d736d239cbb3d8`

---

## 2. Exact JSON Schema & Bit-Encoding Convention

All triples on `{0, ..., n-1}` are indexed in **colexicographic order** (`sorted(combinations(range(n), 3), key=lambda t: t[::-1])`):
- $n = 4$: $4$ triples (bits `0..3`), $n = 5$: $10$ triples (bits `0..9`), $n = 6$: $20$ triples (bits `0..19`), $n = 7$: $35$ triples (bits `0..34`).
- An $n$-vertex 3-graph $H$ is encoded as a nonnegative integer bitmask where bit $j$ is $1$ iff the $j$-th colex triple is an edge. $H$ is $K_4^{(3)}$-free iff no 4-subset has all 4 of its triples set.
- **Ordered induced subgraph bitmask $H[v_0, \dots, v_{m-1}]$:** bit $j$ is $1$ iff $\{v_a, v_b, v_c\} \in E(H)$, where $(a, b, c)$ is the $j$-th colex triple on $\{0, \dots, m-1\}$. In particular, vertex $0$ of $H[\pi(0), \dots, \pi(4)]$ corresponds to $\pi(0)$ in $H$.
- **Pushforward action $\pi(J)$:** for $\pi \in S_n$, $\pi(J)$ is the 3-graph with edge set $\{\{\pi(a), \pi(b), \pi(c)\} : \{a, b, c\} \in E(J)\}$.

Top-level keys of `cert_107a.json` (all exact integers):
- `S = 50000000`, `C = 100000000000`, `P = 3343803`, `Q = 6000000`
- Common integer denominator $D := 210 \cdot 120 \cdot S^2 = 63{,}000{,}000{,}000{,}000{,}000{,}000$ ($6.3 \times 10^{19}$).
- `w`: `1024 × 5` matrix of signed integers representing the 5-vertex degree-stationarity functional $w(J, r)$ for 5-vertex 3-graph bitmask $J \in \{0,\dots,1023\}$ and vertex $r \in \{0,\dots,4\}$.
- `blocks`: list of `26` objects, each with:
  - `k` $\in \{1, 3, 5\}$ (number of labelled root vertices; flag order is $m = (7 + k)/2 \in \{4, 5, 6\}$),
  - `typ`: $\binom{k}{3}$-bit mask of the $K_4^{(3)}$-free rooted type $\sigma$,
  - `flags`: list of $n_b$ distinct $\binom{m}{3}$-bit masks of $K_4^{(3)}$-free $\sigma$-flags whose bottom $\binom{k}{3}$ bits equal `typ` (total `15,527` flags across 26 blocks),
  - `vec`: $n_b \times r_b$ exact integer factor matrix $V_b$ ($r_b > 0$, total `2,605` ranks across 26 blocks), defining the PSD Gram block $G_b = V_b V_b^\top \succeq 0$ automatically.
- `claimed_peak = 35109936742797781349`, `claimed_max_mask = 22865249467`
- `claimed_bound_num = 27624129189731083697`, `claimed_bound_den = 49567735803096000000`

---

## 3. Exact Mathematical Evaluation & Certification Gates

1. **Symmetry & slope positivity of `w`:**
   - Verify exact $S_5$-equivariance under the pushforward action: $w(J, r) = w(\pi(J), \pi(r))$ for all $\pi \in S_5$, $J \in \{0,\dots,1023\}$, $r \in \{0,\dots,4\}$.
   - Let $w_{\min} = \min_J \sum_{r=0}^4 w(J, r)$ and $w_{\max} = \max_J \sum_{r=0}^4 w(J, r)$. Verify $5C + w_{\min} > 0$.

2. **Validity of all 26 Gram blocks:**
   - All pairs `(k, typ)` satisfy $k \in \{1, 3, 5\}$, $0 \le \mathrm{typ} < 2^{\binom{k}{3}}$, are distinct, and are $K_4^{(3)}$-free.
   - Every flag in `flags` satisfies $0 \le \mathrm{flag} < 2^{\binom{m}{3}}$, is $K_4^{(3)}$-free, has bottom $\binom{k}{3}$ bits equal to `typ`, and no two flags in the same block are isomorphic via a permutation fixing `{0..k-1}` pointwise.
   - `vec` is an exact integer $n_b \times r_b$ matrix with $n_b = |\mathrm{flags}| > 0$ and $r_b > 0$.

3. **Exact integer objective $D \cdot \Phi(H)$ on every $K_4^{(3)}$-free 7-vertex 3-graph $H$:**
   Over all $7! = 5040$ vertex permutations $\pi \in S_7$:
   - **Edge density term:** $e(H) \cdot (D / 35)$ where $e(H)$ is the edge count of $H$ (`D / 35 = 1800000000000000000`).
   - **Gram SOS terms ($k \in \{1, 3, 5\}$, $m = (7 + k)/2$):**
     Let $\mu_b = |\{\tau(\mathrm{typ}_b) : \tau \in S_k\}| = k! / |\mathrm{Aut}(\mathrm{typ}_b)|$ be the number of distinct labelled orientations of $\mathrm{typ}_b$. For each $\pi \in S_7$, form the ordered induced $m$-vertex 3-graphs $f = H[\pi(0),\dots,\pi(m-1)]$ and $g = H[\pi(0),\dots,\pi(k-1),\pi(m),\dots,\pi(6)]$. A block $b$ of root count $k$ matches $\pi$ **iff** the induced root subgraph $H[\pi(0),\dots,\pi(k-1)]$ equals $\mathrm{typ}_b$ literally as a labelled bitmask (fixing `{0..k-1}` pointwise) and $f, g$ match `flags[i]`, `flags[j]` of block $b$ under permutations of the non-root vertices `{k..m-1}` only; when both match block $b$, add $\mu_b \cdot \langle V_b[i], V_b[j] \rangle$. Multiply each $k$-sum over $\pi \in S_7$ by $f_{\mathrm{gram}} = D / (5040 \cdot S^2) = 5$ to obtain $\mathrm{SOS}_k(H)$.
   - **Signed degree-stationarity term:**
     With $k_{\mathrm{stat}} := D / (105 \cdot C \cdot Q) = 1$,
     $$\mathrm{stat}(H) := \frac{k_{\mathrm{stat}}}{48} \sum_{\pi \in S_7} w\!\bigl(H[\pi(0),\dots,\pi(4)],\; 0\bigr) \cdot \bigl(Q \cdot \mathbf{1}_{\{\pi(0),\pi(5),\pi(6)\} \in E(H)} - P\bigr),$$
     where the sum is exact-integer divisible by $48 = 4! \cdot 2!$ by $S_5$-equivariance of $w$.
   - **Combined value:** $D \cdot \Phi(H) := e(H) \cdot (D / 35) + \mathrm{SOS}_1(H) + \mathrm{SOS}_3(H) + \mathrm{SOS}_5(H) + \mathrm{stat}(H)$.

4. **Exhaustive 7-vertex sweep & bound derivation:**
   - Enumerate all `1,295,600` isomorphism classes of $K_4^{(3)}$-free 7-vertex 3-graphs (check Burnside labelled sum equals `6,328,684,392`).
   - Verify $D \cdot \Phi(H) \le M_{\mathrm{peak}} = 35109936742797781349$ on every class, with equality attained at `claimed_max_mask = 22865249467`.
   - From Razborov's degree-stationarity identity ($\pi + \mathbb{E}[(\mathrm{SOS}_1 + \mathrm{SOS}_3 + \mathrm{SOS}_5)/D] + (\pi - P/Q)\frac{\bar{w}}{5C} \le M_{\mathrm{peak}}/D$ with $\mathbb{E}[\mathrm{SOS}_k] \ge 0$ and $\bar{w} \in [w_{\min}, w_{\max}]$), set $\Delta := M_{\mathrm{peak}} Q - P D$ and slope $s := 5C + w_{\min}$ if $\Delta \ge 0$ else $5C + w_{\max}$ ($s > 0$). The exact rational bound is
     $$B_{\mathrm{cert}} = \frac{P}{Q} + \frac{5 C \cdot \Delta}{D \cdot Q \cdot s}.$$

---

## 4. Exact Expected Intermediate Values & Single-Graph Smoke Test

| Quantity | Exact Integer Value | Decimal / Check |
|---|---|---|
| $D = 210 \cdot 120 \cdot S^2$ | `63000000000000000000` | $6.3 \times 10^{19}$ |
| $w_{\min}$ / $w_{\max}$ | `-106605271404` / `378774530242` | $5C + w_{\min} = 393394728596 > 0$ |
| 7-vertex $K_4^{(3)}$-free classes / labelled | `1,295,600` / `6,328,684,392` | Exact Burnside match |
| $M_{\mathrm{peak}}$ (at mask `22865249467`) | `35109936742797781349` | $\Delta = M_{\mathrm{peak}} Q - P D = 31456786688094000000 > 0$ |
| Exact reduced bound $B_{\mathrm{cert}}$ | `27624129189731083697 / 49567735803096000000` | `0.5573006057703705... < 0.557300606` |

**Single-graph clean-room smoke test at `mask = 22865249467` ($e(H) = 15$):**
- `edge_term` $= 15 \cdot (D/35) = 27000000000000000000$
- $\mathrm{SOS}_1(H) = 199964071360224720$
- $\mathrm{SOS}_3(H) = 1231457130617887080$
- $\mathrm{SOS}_5(H) = 8144204227535384000$
- $\mathrm{stat}(H) = -1465688686715714451$
- Sum $= 35109936742797781349 = M_{\mathrm{peak}}$

---

## 5. Local Workstation Replay for the Lean 4 Reduction Core

- **Toolchain:** `leanprover/lean4:v4.37.1` (zero Mathlib, zero external dependencies).
- **Measured workstation footprint:** **0.75 GB peak RSS**, **17.8 s** wall-clock (`23/23` build jobs, `0` errors, `0` warnings, `0` `sorry` in `Solution.lean`, `0` `native_decide`).
- **Scope:** Formally verifies the Turán $5/9$ template, full $S_5$-equivariance of `w`, slope positivity $5C + w_{\min} > 0$, exact scaling $D = 210 \cdot 120 \cdot S^2$, $K_4^{(3)}$-freeness & distinctness of all 26 block types, exact rational inequalities, and the signed degree-stationarity reduction theorem (`C107aTuran.c107a_turan_upper_bound`). The exhaustive `1,295,600`-class PSD Gram sweep is verified independently from `cert_107a.json` via Section 3 above (see `README.md` for all three external bridges).
- **One-line replay & axiom audit:**
  ```bash
  lake build Challenge Solution && lake env lean AxiomAudit.lean
  ```
  `AxiomAudit.lean` enforces `#print axioms C107aTuran.c107a_turan_upper_bound` = `[propext, Classical.choice, Quot.sound]` via `#guard_msgs`.
