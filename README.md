# Lower $k$-Hitting Edge Densities of the $3$-Cube and Doubly-Edge-Punctured $Q_3$ Separations

Seven compact $Q_4$-lifted exact integer Cholesky flag-algebra certificates (`21,494` bytes total, $S = 4{,}000$, $D_4 = 6{,}144{,}000{,}000$), dual independent AST-audited zero-float pure-stdlib Python verifiers (`6/6` + `5/5` PASS), and a zero-dependency Lean 4.31.0 formalization proving:

- **Theorem 1.1 (Lower $Q_3$ Edge $k$-Hitting Hierarchy $3 \le k \le 6$ & Strict Separations):**
  - $c_e^{(1)}(Q_3) \le 1/4 < 3/10 < 77{,}060{,}223 / 256{,}000{,}000 = 0.3010165 \le c_e^{(3)}(Q_3) \le 1/3$ ($< 3/4$ for $n \ge 35$),
  - $c_e^{(3)}(Q_3) \le 1/3 < 38/100 < 1{,}532{,}271 / 4{,}000{,}000 = 0.3830678 \le c_e^{(4)}(Q_3) \le 1/2$ ($< 2/3$ for $n \ge 64$),
  - $5/12 < 9/20 < 702{,}872{,}917 / 1{,}536{,}000{,}000 = 0.4575996 \le c_e^{(5)}(Q_3) \le c_e^{(6)}(Q_3) = 1/2$ ($< 7/12$ for $n \ge 38$).
- **Theorem 1.2 (Bounds and Rigidity Dichotomy for All Four Doubly-Edge-Punctured $3$-Cubes $Q_3 \setminus \{e_1, e_2\}$):**
  - $2/3 \le \pi_e(Q_3 \setminus P_3) \le 23{,}356{,}387 / 32{,}000{,}000 = 0.7298871 < 73/100 < 3/4 \le \pi_e(Q_3)$ ($< 3/4$ for $n \ge 145$),
  - $2/3 \le \pi_e(Q_3^{(-2,\mathrm{anti})}) \le 195{,}982{,}013 / 256{,}000{,}000 < 77/100$ ($< 5/6$ for $n \ge 19$),
  - $2/3 \le \pi_e(Q_3^{(-2,\mathrm{skew})}) \le 49{,}000{,}203 / 64{,}000{,}000 < 77/100$ ($< 5/6$ for $n \ge 19$),
  - $1/2 \le \pi_e(Q_3^{(-2,\mathrm{opp})}) \le 4{,}955{,}601 / 6{,}400{,}000 < 78/100$ ($< 5/6$ for $n \ge 28$; subcube-embedded lower bound $2/3$).

## Quick Verification

```bash
# 1. Primary AST-audited zero-float verifier (6/6 checks, all 7 certs + exhaustive 3-way Q_4 dichotomy)
python3 verify/verify_zero_float.py

# 2. Independent cross-verifier & verbatim Fraction global-to-local SOS identity audit (5/5 checks, ~0.36s)
python3 verify/verify_cross_and_invariance.py

# 3. Zero-dependency Lean 4.31.0 formalization (~1.1s, 0 sorry, 0 native_decide, standard axioms only)
cd lean && lake build && lake exe q3edge-khitting-hierarchy
```

## Author & License

Lluis Eriksson (`editor@airr.science`), Independent Researcher, Östersund, Sweden. Released under the MIT License.
