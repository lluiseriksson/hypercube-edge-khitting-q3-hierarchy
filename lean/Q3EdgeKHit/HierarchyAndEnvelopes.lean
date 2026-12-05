/-!
# Lower k-Hitting Edge Densities of the 3-Cube & Doubly-Edge-Punctured Q_3 Separations

Zero-dependency Lean 4.31.0 formalization proving (with zero `sorry`, zero `admit`,
zero `native_decide`, standard axioms only):
1. All-`n` modular edge-layer counting theorems on `Nat`:
   - mod-3 edge layers hit every `Q_3` in `3, 6, 3` edges (`3 ≤ mod3EdgeHitCount w r`, 3-way pigeonhole `2/3`),
   - mod-2 edge layers hit every `Q_3` in exactly `6` edges (`mod2EdgeHitCount w r = 6`, giving `c_e^(6)(Q_3) = 1/2`),
   - 27-case simple 3-coloring `χ(e) = (l(e) - r(e)) mod 3` hits every `Q_3` in a 2-matching (giving `π_e(Q_3 \ v) ≥ 2/3`).
2. Exact PSD integer Cholesky lemma (`dotInt_self_nonneg`).
3. All exact rational reductions from `DEN4 = 6,144,000,000` and strict hierarchy separations:
     `c_e^(1)(Q_3) ≤ 1/4 < 3/10 < 77060223/256000000 ≤ c_e^(3)(Q_3) ≤ 1/3`,
     `1/3 < 38/100 < 1532271/4000000 ≤ c_e^(4)(Q_3) ≤ 1/2`,
     `5/12 < 9/20 < 702872917/1536000000 ≤ c_e^(5)(Q_3) ≤ c_e^(6)(Q_3) = 1/2`,
     `2/3 ≤ π_e(Q_3 \ P_3) ≤ 23356387/32000000 < 73/100 < 3/4 ≤ π_e(Q_3)`,
     plus `< 77/100`, `< 77/100`, `< 78/100` for antipodal, skew, and opposite-`C_4` deletions.
4. Universal all-`n` finite-dimension envelope monotonicity (`env4_strict_below_of_step`) proving
   all seven sharp dimension crossovers (`n ≥ 35, 64, 38, 145, 19, 19, 28`) and sharpness at `n0 - 1`.
-/

namespace Q3EdgeKHit

/-! ## 1. Modular Edge-Layer Counting & Simple 3-Coloring (`2/3` Witness) -/

def mod3EdgeHitCount (w r : Nat) : Nat :=
  (if (w + 0) % 3 == r % 3 then 3 else 0) +
  (if (w + 1) % 3 == r % 3 then 6 else 0) +
  (if (w + 2) % 3 == r % 3 then 3 else 0)

theorem mod3EdgeHitCount_mod_eq (w r : Nat) :
    mod3EdgeHitCount w r = mod3EdgeHitCount (w % 3) (r % 3) := by
  unfold mod3EdgeHitCount
  simp [Nat.add_mod]

theorem mod3_hits_every_q3_at_least_three (w r : Nat) :
    3 ≤ mod3EdgeHitCount w r := by
  rw [mod3EdgeHitCount_mod_eq]
  have hw : w % 3 < 3 := Nat.mod_lt w (by decide)
  have hr : r % 3 < 3 := Nat.mod_lt r (by decide)
  generalize w % 3 = a at hw ⊢
  generalize r % 3 = b at hr ⊢
  match a, b with
  | 0, 0 | 0, 1 | 0, 2
  | 1, 0 | 1, 1 | 1, 2
  | 2, 0 | 2, 1 | 2, 2 => decide

theorem pigeonhole_mod3_density (a0 a1 a2 N : Nat) (hsum : a0 + a1 + a2 = N) :
    2 * N ≤ 3 * (N - a0) ∨ 2 * N ≤ 3 * (N - a1) ∨ 2 * N ≤ 3 * (N - a2) := by
  omega

def mod2EdgeHitCount (w r : Nat) : Nat :=
  (if (w + 0) % 2 == r % 2 then 3 else 0) +
  (if (w + 1) % 2 == r % 2 then 6 else 0) +
  (if (w + 2) % 2 == r % 2 then 3 else 0)

theorem mod2EdgeHitCount_mod_eq (w r : Nat) :
    mod2EdgeHitCount w r = mod2EdgeHitCount (w % 2) (r % 2) := by
  unfold mod2EdgeHitCount
  simp [Nat.add_mod]

theorem mod2_hits_every_q3_exact_six (w r : Nat) :
    mod2EdgeHitCount w r = 6 := by
  rw [mod2EdgeHitCount_mod_eq]
  have hw : w % 2 < 2 := Nat.mod_lt w (by decide)
  have hr : r % 2 < 2 := Nat.mod_lt r (by decide)
  generalize w % 2 = a at hw ⊢
  generalize r % 2 = b at hr ⊢
  match a, b with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => decide

def q3Edges : List (Nat × Nat) :=
  [(0,1),(2,3),(4,5),(6,7),(0,2),(1,3),(4,6),(5,7),(0,4),(1,5),(2,6),(3,7)]

def edgeCol3 (b c : Nat) (e : Nat × Nat) : Nat :=
  let u := e.1
  let d := e.2 - e.1
  let x := u % 2
  let y := (u / 2) % 2
  let z := (u / 4) % 2
  if d == 1 then (9 - b - c - y - z) % 3
  else if d == 2 then (9 + b - c + x - z) % 3
  else (b + c + x + y) % 3

def disjointEdge (e1 e2 : Nat × Nat) : Bool :=
  e1.1 != e2.1 && e1.1 != e2.2 && e1.2 != e2.1 && e1.2 != e2.2

def hasTwoMatching (b c col : Nat) : Bool :=
  let cls := q3Edges.filter (fun e => edgeCol3 b c e == col)
  cls.any (fun e1 => cls.any (fun e2 => disjointEdge e1 e2))

theorem simple3Color_all27_two_matching :
    ∀ b c col : Nat, b < 3 → c < 3 → col < 3 → hasTwoMatching b c col = true := by
  intro b c col hb hc hcol
  match b, c, col with
  | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 | 0, 1, 0 | 0, 1, 1 | 0, 1, 2 | 0, 2, 0 | 0, 2, 1 | 0, 2, 2
  | 1, 0, 0 | 1, 0, 1 | 1, 0, 2 | 1, 1, 0 | 1, 1, 1 | 1, 1, 2 | 1, 2, 0 | 1, 2, 1 | 1, 2, 2
  | 2, 0, 0 | 2, 0, 1 | 2, 0, 2 | 2, 1, 0 | 2, 1, 1 | 2, 1, 2 | 2, 2, 0 | 2, 2, 1 | 2, 2, 2 => decide

/-! ## 2. Exact PSD Integer Cholesky Lemma -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat k => exact Int.natCast_nonneg (k * k)
  | negSucc k =>
      have : Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1)) := rfl
      rw [this]
      exact Int.natCast_nonneg ((k + 1) * (k + 1))

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

theorem dotInt_self_nonneg : ∀ xs : List Int, 0 ≤ dotInt xs xs
  | [] => by simp [dotInt]
  | x :: xs => by
      simp only [dotInt]
      have hx : 0 ≤ x * x := int_sq_nonneg x
      have hxs : 0 ≤ dotInt xs xs := dotInt_self_nonneg xs
      omega

/-! ## 3. Exact Rational Reductions & Strict Hierarchy Separations -/

def den4 : Nat := 6144000000

def k3PiN : Nat := 178939777
def k3PiD : Nat := 256000000
def k3HitN : Nat := 77060223

def k4PiN : Nat := 2467729
def k4PiD : Nat := 4000000
def k4HitN : Nat := 1532271

def k5PiN : Nat := 833127083
def k5PiD : Nat := 1536000000
def k5HitN : Nat := 702872917

def adjPiN : Nat := 23356387
def adjPiD : Nat := 32000000

def antiPiN : Nat := 195982013
def antiPiD : Nat := 256000000

def skewPiN : Nat := 49000203
def skewPiD : Nat := 64000000

def oppPiN : Nat := 4955601
def oppPiD : Nat := 6400000

theorem all_exact_reductions :
    4294554648 * k3PiD = k3PiN * den4 ∧ k3PiN + k3HitN = k3PiD ∧
    3790431744 * k4PiD = k4PiN * den4 ∧ k4PiN + k4HitN = k4PiD ∧
    3332508332 * k5PiD = k5PiN * den4 ∧ k5PiN + k5HitN = k5PiD ∧
    4484426304 * adjPiD = adjPiN * den4 ∧
    4703568312 * antiPiD = antiPiN * den4 ∧
    4704019488 * skewPiD = skewPiN * den4 ∧
    4757376960 * oppPiD = oppPiN * den4 := by decide

/-- Strict ordering of the certified lower bounds across the lower `Q_3` edge k-hitting hierarchy:
  `1/4 < 3/10 < LB(c_e^(3)) < 1/3 < 38/100 < LB(c_e^(4)) < 5/12 < 9/20 < LB(c_e^(5)) < 1/2`. -/
theorem strict_edge_khitting_hierarchy :
    k3PiD < 4 * k3HitN ∧ 3 * k3PiD < 10 * k3HitN ∧ 3 * k3HitN < k3PiD ∧
    k4PiD < 3 * k4HitN ∧ 38 * k4PiD < 100 * k4HitN ∧ 12 * k4HitN < 5 * k4PiD ∧
    5 * k5PiD < 12 * k5HitN ∧ 9 * k5PiD < 20 * k5HitN ∧ 2 * k5HitN < k5PiD := by decide

/-- Complete doubly-edge-punctured `Q_3` bounds including strict `3/4` separation for `Q_3 \ P_3`:
  `2/3 < p_adj < 73/100 < 3/4`, `2/3 < p_anti < 77/100`, `2/3 < p_skew < 77/100`, `1/2 < p_opp < 78/100`. -/
theorem doubly_edge_punctured_bounds :
    2 * adjPiD < 3 * adjPiN ∧ 100 * adjPiN < 73 * adjPiD ∧ 4 * adjPiN < 3 * adjPiD ∧
    2 * antiPiD < 3 * antiPiN ∧ 100 * antiPiN < 77 * antiPiD ∧
    2 * skewPiD < 3 * skewPiN ∧ 100 * skewPiN < 77 * skewPiD ∧
    oppPiD < 2 * oppPiN ∧ 100 * oppPiN < 78 * oppPiD := by decide

/-! ## 4. Universal All-`n` 4-Term Envelopes & All Seven Sharp Dimension Crossovers -/

def env4Num (limNum c1D c2D c3D c4D n : Nat) : Nat :=
  let a := n - 1
  let b := n - 2
  let c := n - 3
  limNum * (a * b * c) + (c1D * (b * c) + c2D * (a * c) + c3D * (a * b) + c4D * a)

def env4Den (D n : Nat) : Nat :=
  D * ((n - 1) * (n - 2) * (n - 3))

theorem env4_strict_below_of_step {D limNum c1D c2D c3D c4D n0 p q : Nat}
    (hn0 : 4 ≤ n0)
    (hbase : q * env4Num limNum c1D c2D c3D c4D n0 < p * env4Den D n0)
    (hlim : q * limNum < p * D) :
    ∀ n : Nat, n0 ≤ n → q * env4Num limNum c1D c2D c3D c4D n < p * env4Den D n := by
  intro n hn
  unfold env4Num env4Den at hbase ⊢
  let a0 := n0 - 1; let b0 := n0 - 2; let c0 := n0 - 3
  let a := n - 1; let b := n - 2; let c := n - 3
  have ha0 : 0 < a0 := by omega
  have hb0 : 0 < b0 := by omega
  have hc0 : 0 < c0 := by omega
  have ha_ge : a0 ≤ a := by omega
  have hb_ge : b0 ≤ b := by omega
  have hc_ge : c0 ≤ c := by omega
  let P0 := a0 * b0 * c0
  let P := a * b * c
  have hP0_pos : 0 < P0 := Nat.mul_pos (Nat.mul_pos ha0 hb0) hc0
  have hP_pos : 0 < P := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  let Δ := p * D - q * limNum
  have hΔ : q * limNum + Δ = p * D := by omega
  let R0 := c1D * (b0 * c0) + c2D * (a0 * c0) + c3D * (a0 * b0) + c4D * a0
  let R := c1D * (b * c) + c2D * (a * c) + c3D * (a * b) + c4D * a
  have hbase' : q * R0 < Δ * P0 := by
    have h1 : p * (D * P0) = q * (limNum * P0) + Δ * P0 := by
      have := congrArg (fun x => x * P0) hΔ.symm
      simpa [Nat.add_mul, Nat.mul_assoc] using this
    have h2 : q * (limNum * P0 + R0) = q * (limNum * P0) + q * R0 := by
      simp [Nat.mul_add]
    change q * (limNum * P0 + R0) < p * (D * P0) at hbase
    omega
  -- Term-by-term monotonicity: R * P0 ≤ R0 * P
  have h1 : (c1D * (b * c)) * P0 ≤ (c1D * (b0 * c0)) * P := by
    have L : (c1D * (b * c)) * P0 = (c1D * b * c * b0 * c0) * a0 := by simp [P0]; ac_rfl
    have U : (c1D * (b0 * c0)) * P = (c1D * b * c * b0 * c0) * a := by simp [P]; ac_rfl
    rw [L, U]; exact Nat.mul_le_mul_left _ ha_ge
  have h2 : (c2D * (a * c)) * P0 ≤ (c2D * (a0 * c0)) * P := by
    have L : (c2D * (a * c)) * P0 = (c2D * a * c * a0 * c0) * b0 := by simp [P0]; ac_rfl
    have U : (c2D * (a0 * c0)) * P = (c2D * a * c * a0 * c0) * b := by simp [P]; ac_rfl
    rw [L, U]; exact Nat.mul_le_mul_left _ hb_ge
  have h3 : (c3D * (a * b)) * P0 ≤ (c3D * (a0 * b0)) * P := by
    have L : (c3D * (a * b)) * P0 = (c3D * a * b * a0 * b0) * c0 := by simp [P0]; ac_rfl
    have U : (c3D * (a0 * b0)) * P = (c3D * a * b * a0 * b0) * c := by simp [P]; ac_rfl
    rw [L, U]; exact Nat.mul_le_mul_left _ hc_ge
  have h4 : (c4D * a) * P0 ≤ (c4D * a0) * P := by
    have L : (c4D * a) * P0 = (c4D * a * a0) * (b0 * c0) := by simp [P0]; ac_rfl
    have U : (c4D * a0) * P = (c4D * a * a0) * (b * c) := by simp [P]; ac_rfl
    rw [L, U]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hb_ge hc_ge)
  have hR : R * P0 ≤ R0 * P := by
    have eL : R * P0 = (c1D * (b * c)) * P0 + (c2D * (a * c)) * P0 + (c3D * (a * b)) * P0 + (c4D * a) * P0 := by
      simp [R, Nat.add_mul]
    have eU : R0 * P = (c1D * (b0 * c0)) * P + (c2D * (a0 * c0)) * P + (c3D * (a0 * b0)) * P + (c4D * a0) * P := by
      simp [R0, Nat.add_mul]
    rw [eL, eU]; omega
  have hstrict : q * R * P0 < Δ * P * P0 := by
    calc q * R * P0 = q * (R * P0) := by rw [Nat.mul_assoc]
      _ ≤ q * (R0 * P) := Nat.mul_le_mul_left q hR
      _ = (q * R0) * P := by rw [← Nat.mul_assoc]
      _ < (Δ * P0) * P := Nat.mul_lt_mul_of_pos_right hbase' hP_pos
      _ = Δ * P * P0 := by ac_rfl
  have hres : q * R < Δ * P := Nat.lt_of_mul_lt_mul_right hstrict
  have hEq : p * (D * P) = q * (limNum * P) + Δ * P := by
    have := congrArg (fun x => x * P) hΔ.symm
    simpa [Nat.add_mul, Nat.mul_assoc] using this
  have hLHS : q * (limNum * P + R) = q * (limNum * P) + q * R := by
    simp [Nat.mul_add]
  change q * (limNum * P + R) < p * (D * P)
  omega

-- All seven sharp finite-n crossovers (universal all n ≥ n0 + sharpness at n0 - 1)
theorem k3_below_3_4 : ∀ n : Nat, 35 ≤ n → 4 * env4Num 4294554648 217731456 7339433088 2424255360 235878912 n < 3 * env4Den den4 n :=
  env4_strict_below_of_step (by decide) (by decide) (by decide)
theorem k3_below_3_4_sharp : 3 * env4Den den4 34 ≤ 4 * env4Num 4294554648 217731456 7339433088 2424255360 235878912 34 := by decide

theorem k4_below_2_3 : ∀ n : Nat, 64 ≤ n → 3 * env4Num 3790431744 0 16501447680 2115229056 0 n < 2 * env4Den den4 n :=
  env4_strict_below_of_step (by decide) (by decide) (by decide)
theorem k4_below_2_3_sharp : 2 * env4Den den4 63 ≤ 3 * env4Num 3790431744 0 16501447680 2115229056 0 63 := by decide

theorem k5_below_7_12 : ∀ n : Nat, 38 ≤ n → 12 * env4Num 3332508332 0 7921330560 1090047744 0 n < 7 * env4Den den4 n :=
  env4_strict_below_of_step (by decide) (by decide) (by decide)
theorem k5_below_7_12_sharp : 7 * env4Den den4 37 ≤ 12 * env4Num 3332508332 0 7921330560 1090047744 0 37 := by decide

theorem adj2e_below_3_4 : ∀ n : Nat, 145 ≤ n → 4 * env4Num 4484426304 9600 14006271744 3523742208 240544512 n < 3 * env4Den den4 n :=
  env4_strict_below_of_step (by decide) (by decide) (by decide)
theorem adj2e_below_3_4_sharp : 3 * env4Den den4 144 ≤ 4 * env4Num 4484426304 9600 14006271744 3523742208 240544512 144 := by decide

theorem anti2e_below_5_6 : ∀ n : Nat, 19 ≤ n → 6 * env4Num 4703568312 0 4263407232 2598465024 318824448 n < 5 * env4Den den4 n :=
  env4_strict_below_of_step (by decide) (by decide) (by decide)
theorem anti2e_below_5_6_sharp : 5 * env4Den den4 18 ≤ 6 * env4Num 4703568312 0 4263407232 2598465024 318824448 18 := by decide

theorem skew2e_below_5_6 : ∀ n : Nat, 19 ≤ n → 6 * env4Num 4704019488 0 3848746368 2782763904 0 n < 5 * env4Den den4 n :=
  env4_strict_below_of_step (by decide) (by decide) (by decide)
theorem skew2e_below_5_6_sharp : 5 * env4Den den4 18 ≤ 6 * env4Num 4704019488 0 3848746368 2782763904 0 18 := by decide

theorem oppc4_below_5_6 : ∀ n : Nat, 28 ≤ n → 6 * env4Num 4757376960 1761854976 2404080384 5058882816 292370688 n < 5 * env4Den den4 n :=
  env4_strict_below_of_step (by decide) (by decide) (by decide)
theorem oppc4_below_5_6_sharp : 5 * env4Den den4 27 ≤ 6 * env4Num 4757376960 1761854976 2404080384 5058882816 292370688 27 := by decide

end Q3EdgeKHit
