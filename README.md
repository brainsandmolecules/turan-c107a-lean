# Constant 107a — Algebraic & Degree-Stationarity Reduction Core (`B_cert < 0.557300605771`)

Zero-Mathlib Lean 4.37.1 pure-kernel formalization (`decide +kernel`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of the finite algebraic,
symmetry, and signed degree-stationarity reduction core for `teorth/optimizationproblems`
Constant 107a (`C_107 = π(K_4^(3))`), bundled with the complete standalone zero-float Python
certificate and verifier.

## Certified Result
- Exact rational upper bound: **`27624129189731083697 / 49567735803096000000 = 0.557300605770... < 0.557300605771`**
- Strictly beats `[Cor2026]` (`13712639322115603 / 24605275456776000 = 0.557304848962...`, unrefereed)
  by `-4.243 × 10⁻⁶`, and verified `[LV2026]` (`0.55753`).
- Certificate parameters: `P = 3343803`, `Q = 6000000`, `S = 50000000`, `C = 100000000000`, `D = 63000000000000000000`,
  exact integer peak `M_peak = 35109936742797781349` (maximizer mask `22865249467`),
  `26` Gram factor blocks (`15527` flags, `2605` total ranks),
  slope enclosure `wmin = -106605271404`, `wmax = 378774530242` (`5*C + wmin > 0`).
- Certificate SHA-256 (`certificate/cert_107a.json`): `e40ffb4260c8bd32a1ac4018dd8311f4be4e41da66a72d3ab5fc937ce5080480`
- Standalone zero-float verifier SHA-256 (`certificate/verify_107a.py`): `446c2e949b6e3b214296dfe4d5d66cae5765eee91915af0f77d736d239cbb3d8`

## Scope & Verification Boundary
- **Proved in Lean 4.37.1 pure kernel (`Solution.lean`, zero `sorry`, zero `native_decide`):**
  1. Finite `Fin 3` Turán `5/9` blowup template (`K_4^(3)`-free across all 81 quads, density `15/27 = 5/9`).
  2. Full `S_5`-equivariance of the `1,024 × 5` degree-stationarity table `w` across all `120` permutations via Coxeter generation (`(0 1)` and `(0 1 2 3 4)`).
  3. Exact row-sum enclosure `wmin ≤ sum(w m) ≤ wmax`, positive slope `5*C + wmin > 0`, and exact scaling `D = 210 * 120 * S^2`.
  4. `K_4^(3)`-freeness and distinctness of all 26 Gram block types.
  5. Exact rational bound identity and strict inequality `5/9 < 27624129189731083697/49567735803096000000 < [Cor2026]`.
  6. Rational post-expectation signed degree-stationarity reduction theorem `turan_bound_of_stationarity_ineq`.
- **External to Lean (three explicit bridges):**
  1. Analytic flag-algebra / Lagrangian stationarity bridge (definition of `π(K_4^(3))`, i.i.d. 7-slot sampling, `E[L_k(H)] ≥ 0`, `E[T(H)] = (p - P/Q) μ`, and `ℝ → ℚ` continuity transfer).
  2. Exhaustive `1,295,600`-class (`6,328,684,392`-labelled-graph) exact-integer PSD Gram sweep discharging `D * Phi(H) ≤ M_peak`, verified by the bundled zero-float Python verifier `certificate/verify_107a.py` (`python -B -O -W error`, `8/8` adversarial tamper controls, `0` AST violations).
  3. Asymptotic blowup transfer lifting the finite `Fin 3` check to `π(K_4^(3)) ≥ 5/9`.

## Independent Replay
```sh
# 1. Pure-kernel Lean 4.37.1 build + #guard_msgs axiom check
lake build

# 2. Full zero-float 1,295,600-class exact integer verification (~160 s, Python 3 stdlib only)
python3 -B -O -W error certificate/verify_107a.py certificate/cert_107a.json
```
