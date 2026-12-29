import Mathlib

/-! Lemmas 2.2, 2.3, 3.1, 3.3 and 3.5, Theorem 3.7 without the statement on v_2(N - 2), Theorems A and B; Theorem A
by the case analysis with the Jacobi symbol and Theorem B by an induction on the 2-adic valuation, as
described in README.md, without Hilbert symbols: if a triangle with integer sides has R/r = N an integer, then
N = 2 (mod 8), and for N >= 3 the 2-adic valuation of N - 2 is odd. -/

namespace HC07

open scoped NumberTheorySymbols

/-- The triangle with integer sides `a, b, c` is nondegenerate and has `R/r = N`:
`R/r = 2abc/((b+c-a)(c+a-b)(a+b-c))`, cleared of denominators. -/
def HasRatio (N a b c : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < b + c - a ∧ 0 < c + a - b ∧ 0 < a + b - c ∧
    2 * a * b * c = N * ((b + c - a) * (c + a - b) * (a + b - c))

/-- The descent quartic `W^2 = d s^4 + 2(2N^2-2N-1) s^2 t^2 + ((4N+1)/d) t^4` has a point over
the `p`-adic numbers with `(s, t)` not `(0, 0)`. -/
def LocallySoluble (p : ℕ) [Fact p.Prime] (N d : ℤ) : Prop :=
  ∃ s t W : ℚ_[p], (s ≠ 0 ∨ t ≠ 0) ∧
    W ^ 2 = d * s ^ 4 + 2 * (2 * N ^ 2 - 2 * N - 1) * s ^ 2 * t ^ 2 + (4 * N + 1) / d * t ^ 4

/-! ### The definition against the formulas for R and r -/

/-- With `K` the area by Heron's formula, `R = abc/(4K)` and `r = K/s0` (`s0` the half
perimeter), `R/r = N` is the equation of `HasRatio`. -/
theorem ratio_iff (a b c N : ℝ) (hx : 0 < b + c - a) (hy : 0 < c + a - b) (hz : 0 < a + b - c) :
    let s0 := (a + b + c) / 2
    let K := Real.sqrt (s0 * (s0 - a) * (s0 - b) * (s0 - c))
    (a * b * c / (4 * K)) / (K / s0) = N ↔
      2 * a * b * c = N * ((b + c - a) * (c + a - b) * (a + b - c)) := by
  intro s0 K
  have hs : 0 < s0 := by simp only [s0]; linarith
  have hP : s0 * (s0 - a) * (s0 - b) * (s0 - c)
      = s0 * ((b + c - a) * (c + a - b) * (a + b - c)) / 8 := by simp only [s0]; ring
  have hQ : 0 < (b + c - a) * (c + a - b) * (a + b - c) := by positivity
  have hpos : 0 < s0 * (s0 - a) * (s0 - b) * (s0 - c) := by rw [hP]; positivity
  have hK : 0 < K := Real.sqrt_pos.2 hpos
  have hK2 : K ^ 2 = s0 * ((b + c - a) * (c + a - b) * (a + b - c)) / 8 := by
    rw [← hP]; exact Real.sq_sqrt hpos.le
  have e : (a * b * c / (4 * K)) / (K / s0) = a * b * c * s0 / (4 * K ^ 2) := by
    field_simp
  rw [e, hK2, div_eq_iff (by positivity)]
  constructor
  · intro h
    have : s0 * (2 * a * b * c) = s0 * (N * ((b + c - a) * (c + a - b) * (a + b - c))) := by
      linear_combination 2 * h
    exact mul_left_cancel₀ hs.ne' this
  · intro h
    linear_combination (s0 / 2) * h

/-! ### Lemma 2.2 -/

/-- Lemma 2.2: a positive solution of the cubic gives a point of `E_N` with `u < 0`. -/
theorem point_on_curve (N x y z : ℚ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : (x + y + z) * (x * y + y * z + z * x) = (4 * N + 1) * (x * y * z)) :
    let u := -(x * y + y * z + z * x) / y ^ 2
    let v := 2 * N * (x - z) / (x + z) * u
    u < 0 ∧ v ^ 2 = u ^ 3 + 2 * (2 * N ^ 2 - 2 * N - 1) * u ^ 2 + (4 * N + 1) * u := by
  intro u v
  constructor
  · simp only [u]
    apply div_neg_of_neg_of_pos
    · have : 0 < x * y + y * z + z * x := by positivity
      linarith
    · positivity
  · have hN : N = (x + y) * (y + z) * (z + x) / (4 * (x * y * z)) := by
      field_simp
      linear_combination -h
    simp only [u, v]
    rw [hN]
    have : x + z ≠ 0 := by positivity
    field_simp
    ring

/-! ### Lemma 2.3 -/

theorem int_of_sq (q : ℚ) (k : ℤ) (h : q ^ 2 = k) : ∃ m : ℤ, q = m := by
  have h1 : (q ^ 2).den = 1 := by rw [h]; simp
  rw [Rat.den_pow] at h1
  have h2 : q.den = 1 := by
    rcases Nat.pow_eq_one.1 h1 with h | h
    · exact h
    · omega
  exact ⟨q.num, (Rat.den_eq_one_iff q).1 h2 |>.symm⟩

/-- The descent for a given squarefree class `d`: `u = d r^2`. -/
theorem descent_class (A B d : ℤ) (hB : B ≠ 0) (hd : Squarefree d) (r v : ℚ) (hr : 0 < r)
    (h : v ^ 2 = (d * r ^ 2) ^ 3 + A * (d * r ^ 2) ^ 2 + B * (d * r ^ 2)) :
    d ∣ B ∧ ∃ W : ℤ, W ^ 2 = d * r.num ^ 4 + A * r.num ^ 2 * (r.den : ℤ) ^ 2
        + B / d * (r.den : ℤ) ^ 4 ∧ (W : ℚ) = v * (r.den : ℚ) ^ 3 / (d * r.num) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = r.num := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (r.den : ℤ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Rat.num_pos.2 hr
  have ht0 : 0 < t := by rw [ht]; exact_mod_cast r.den_pos
  have hcop : IsCoprime s t := by
    rw [hs, ht, Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using r.reduced
  have hrst : r = s / t := by
    rw [hs, ht]; exact_mod_cast (Rat.num_div_den r).symm
  have htQ : ((r.den : ℚ)) = (t : ℚ) := by rw [ht]; norm_cast
  rw [htQ, ← hs, ← ht]
  have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast hs0.ne'
  have htQ0 : (t : ℚ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hm : (v * t ^ 3 / s) ^ 2
      = ((d * (d ^ 2 * s ^ 4 + A * d * s ^ 2 * t ^ 2 + B * t ^ 4) : ℤ) : ℚ) := by
    push_cast
    rw [div_pow, mul_pow, h, hrst]
    field_simp
  obtain ⟨m, hm'⟩ := int_of_sq _ _ hm
  have hmZ : m ^ 2 = d * (d ^ 2 * s ^ 4 + A * d * s ^ 2 * t ^ 2 + B * t ^ 4) := by
    rw [hm'] at hm; exact_mod_cast hm
  have hdm : d ∣ m := (hd.dvd_pow_iff_dvd two_ne_zero).1 ⟨_, hmZ⟩
  obtain ⟨W, rfl⟩ := hdm
  have hW : d * W ^ 2 = d ^ 2 * s ^ 4 + A * d * s ^ 2 * t ^ 2 + B * t ^ 4 := by
    apply mul_left_cancel₀ hd0
    linear_combination hmZ
  have hdt : IsCoprime d t := by
    apply isCoprime_of_prime_dvd (fun h => hd0 h.1)
    intro q hq hqd hqt
    obtain ⟨d', rfl⟩ := hqd
    obtain ⟨t', rfl⟩ := hqt
    have hqd' : ¬ q ∣ d' := by
      rintro ⟨w, rfl⟩
      exact hq.not_isUnit (hd q ⟨w, by ring⟩)
    have hqs : ¬ q ∣ s := fun h =>
      hq.not_isUnit (hcop.isUnit_of_dvd' h (dvd_mul_right _ _))
    have e1 : d' * W ^ 2 = q * d' ^ 2 * s ^ 4 + A * d' * s ^ 2 * q ^ 2 * t' ^ 2
        + B * q ^ 3 * t' ^ 4 := by
      apply mul_left_cancel₀ hq.ne_zero
      linear_combination hW
    have hqW : q ∣ W := by
      have : q ∣ d' * W ^ 2 :=
        ⟨d' ^ 2 * s ^ 4 + A * d' * s ^ 2 * q * t' ^ 2 + B * q ^ 2 * t' ^ 4, by rw [e1]; ring⟩
      exact hq.dvd_of_dvd_pow ((hq.dvd_or_dvd this).resolve_left hqd')
    obtain ⟨W', rfl⟩ := hqW
    have e2 : q * (d' * W' ^ 2 - A * d' * s ^ 2 * t' ^ 2 - B * q * t' ^ 4) = d' ^ 2 * s ^ 4 := by
      apply mul_left_cancel₀ hq.ne_zero
      linear_combination e1
    rcases hq.dvd_or_dvd (Dvd.intro _ e2) with h | h
    · exact hqd' (hq.dvd_of_dvd_pow h)
    · exact hqs (hq.dvd_of_dvd_pow h)
  have hdB : d ∣ B := by
    have : d ∣ B * t ^ 4 :=
      ⟨W ^ 2 - d * s ^ 4 - A * s ^ 2 * t ^ 2, by linear_combination -hW⟩
    exact (hdt.pow_right).dvd_of_dvd_mul_right this
  refine ⟨hdB, W, ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := hdB
    rw [Int.mul_ediv_cancel_left _ hd0]
    apply mul_left_cancel₀ hd0
    linear_combination hW
  · push_cast at hm'
    rw [eq_div_iff (mul_ne_zero hdQ hsQ)]
    rw [div_eq_iff hsQ] at hm'
    linear_combination -hm'

/-- Every nonzero integer is a squarefree integer of the same sign times a nonzero square. -/
theorem exists_squarefree_part (n : ℤ) (hn : n ≠ 0) :
    ∃ d b : ℤ, Squarefree d ∧ 0 < b ∧ n = d * b ^ 2 := by
  obtain ⟨b, a, hab, ha⟩ := exists_sq_mul_squarefree n.natAbs
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · simp at hab; omega
    · exact h
  have haZ : Squarefree (a : ℤ) := Int.squarefree_natCast.2 ha
  have hZ : (b : ℤ) ^ 2 * a = |n| := by rw [Int.abs_eq_natAbs, ← hab]; push_cast; ring
  rcases abs_choice n with h | h
  · exact ⟨a, b, haZ, by exact_mod_cast hb, by rw [h] at hZ; linarith⟩
  · refine ⟨-a, b, ?_, by exact_mod_cast hb, by rw [h] at hZ; linarith⟩
    exact Int.squarefree_natAbs.1 (by simpa using ha)

/-- Lemma 2.3: descent via the 2-isogeny `E'_N -> E_N` whose kernel is generated by the point `(0, 0)` of `E'_N`. -/
theorem descent (A B : ℤ) (hB : B ≠ 0) (u v : ℚ) (hu : u ≠ 0)
    (h : v ^ 2 = u ^ 3 + A * u ^ 2 + B * u) :
    ∃ d s t W : ℤ, Squarefree d ∧ d ∣ B ∧ 1 ≤ s ∧ 1 ≤ t ∧ IsCoprime s t ∧
      u = d * s ^ 2 / t ^ 2 ∧ (d < 0 ↔ u < 0) ∧
      W ^ 2 = d * s ^ 4 + A * s ^ 2 * t ^ 2 + B / d * t ^ 4 ∧ (v = 0 → W = 0) := by
  have hden : (u.den : ℤ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hdenQ : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  obtain ⟨d, b, hd, hb, hdb⟩ := exists_squarefree_part (u.num * u.den)
    (mul_ne_zero (Rat.num_ne_zero.2 hu) hden)
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  have hdpos : (0 : ℚ) < u.den := by exact_mod_cast u.den_pos
  have hr : 0 < (b : ℚ) / u.den := by positivity
  have hur : u = d * ((b : ℚ) / u.den) ^ 2 := by
    have h1 : (u.num : ℚ) * u.den = d * b ^ 2 := by exact_mod_cast hdb
    rw [div_pow, ← mul_div_assoc, ← h1]
    conv_lhs => rw [← Rat.num_div_den u]
    field_simp
  obtain ⟨r, hrdef⟩ : ∃ r : ℚ, r = (b : ℚ) / u.den := ⟨_, rfl⟩
  rw [← hrdef] at hr hur
  rw [hur] at h
  obtain ⟨hdB, W, hW, hWv⟩ := descent_class A B d hB hd r v hr h
  refine ⟨d, r.num, r.den, W, hd, hdB, Rat.num_pos.2 hr, by exact_mod_cast r.den_pos, ?_, ?_,
    ?_, hW, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd] using r.reduced
  · rw [hur]
    conv_lhs => rw [← Rat.num_div_den r]
    push_cast
    ring
  · have hr2 : 0 < r ^ 2 := by positivity
    rw [hur]
    constructor
    · intro hneg
      exact mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hr2
    · intro hneg
      have : (d : ℚ) < 0 := by
        by_contra hc
        push Not at hc
        nlinarith [mul_nonneg hc hr2.le]
      exact_mod_cast this
  · intro hv
    rw [hv] at hWv
    simp at hWv
    exact hWv

/-! ### From p-adic points to congruences between integers -/

theorem approx (p : ℕ) [Fact p.Prime] (k : ℕ) (a b c : ℤ) (x W : ℚ_[p]) (hx : ‖x‖ ≤ 1)
    (h : W ^ 2 = a + b * x ^ 2 + c * x ^ 4) :
    ∃ m w : ℤ, ((p ^ k : ℕ) : ℤ) ∣ a + b * m ^ 2 + c * m ^ 4 - w ^ 2 := by
  obtain ⟨X, rfl⟩ : ∃ X : ℤ_[p], (X : ℚ_[p]) = x := ⟨⟨x, hx⟩, rfl⟩
  have h1 : W ^ 2 = ((a + b * X ^ 2 + c * X ^ 4 : ℤ_[p]) : ℚ_[p]) := by rw [h]; push_cast; ring
  have hW : ‖W‖ ≤ 1 := by
    have : ‖W‖ ^ 2 ≤ 1 := by rw [← norm_pow, h1]; exact PadicInt.norm_le_one _
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
  obtain ⟨Y, rfl⟩ : ∃ Y : ℤ_[p], (Y : ℚ_[p]) = W := ⟨⟨W, hW⟩, rfl⟩
  have h2 : Y ^ 2 = a + b * X ^ 2 + c * X ^ 4 := by
    apply PadicInt.ext
    push_cast at h1 ⊢
    exact h1
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (PadicInt.toZModPow k X)
  obtain ⟨w, hw⟩ := ZMod.intCast_surjective (PadicInt.toZModPow k Y)
  refine ⟨m, w, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h3 := congrArg (PadicInt.toZModPow k) h2
  simp only [map_add, map_mul, map_pow, map_intCast] at h3
  push_cast
  rw [hm, hw, h3]
  ring

/-- A `p`-adic point gives, modulo every power of `p`, integers with `s = 1` or `t = 1`. -/
theorem reduce (p : ℕ) [Fact p.Prime] (k : ℕ) (N d e : ℤ) (hde : d * e = 4 * N + 1)
    (h : LocallySoluble p N d) :
    ∃ s t W : ℤ, (s = 1 ∨ t = 1) ∧ ((p ^ k : ℕ) : ℤ) ∣
      d * s ^ 4 + 2 * (2 * N ^ 2 - 2 * N - 1) * s ^ 2 * t ^ 2 + e * t ^ 4 - W ^ 2 := by
  obtain ⟨s, t, W, hst, hW⟩ := h
  have hd : (d : ℚ_[p]) ≠ 0 := by
    have : d ≠ 0 := by rintro rfl; omega
    exact_mod_cast this
  have he : (4 * N + 1 : ℚ_[p]) / d = e := by
    rw [div_eq_iff hd]
    have : ((d * e : ℤ) : ℚ_[p]) = ((4 * N + 1 : ℤ) : ℚ_[p]) := by rw [hde]
    push_cast at this
    linear_combination -this
  rw [he] at hW
  rcases le_total ‖t‖ ‖s‖ with hle | hle
  · have hs : s ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hle
      have := norm_le_zero_iff.1 hle
      simp_all
    obtain ⟨m, w, hmw⟩ := approx p k d (2 * (2 * N ^ 2 - 2 * N - 1)) e (t / s) (W / s ^ 2)
      (by rw [norm_div]; exact div_le_one_of_le₀ hle (norm_nonneg _))
      (by rw [div_pow, hW]; push_cast; field_simp)
    exact ⟨1, m, w, Or.inl rfl, by convert hmw using 1; ring⟩
  · have ht : t ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hle
      have := norm_le_zero_iff.1 hle
      simp_all
    obtain ⟨m, w, hmw⟩ := approx p k e (2 * (2 * N ^ 2 - 2 * N - 1)) d (s / t) (W / t ^ 2)
      (by rw [norm_div]; exact div_le_one_of_le₀ hle (norm_nonneg _))
      (by rw [div_pow, hW]; push_cast; field_simp; ring)
    exact ⟨m, 1, w, Or.inr rfl, by convert hmw using 1; ring⟩

/-- An integer solution with `s, t` not both zero is a point over every `p`-adic field. -/
theorem soluble_of_int (p : ℕ) [Fact p.Prime] (N d e s t W : ℤ) (hde : d * e = 4 * N + 1)
    (hs : s ≠ 0)
    (h : W ^ 2 = d * s ^ 4 + 2 * (2 * N ^ 2 - 2 * N - 1) * s ^ 2 * t ^ 2 + e * t ^ 4) :
    LocallySoluble p N d := by
  refine ⟨s, t, W, Or.inl (by exact_mod_cast hs), ?_⟩
  have hd : (d : ℚ_[p]) ≠ 0 := by
    have : d ≠ 0 := by rintro rfl; omega
    exact_mod_cast this
  have he : (4 * N + 1 : ℚ_[p]) / d = e := by
    rw [div_eq_iff hd]
    have : ((d * e : ℤ) : ℚ_[p]) = ((4 * N + 1 : ℤ) : ℚ_[p]) := by rw [hde]
    push_cast at this
    linear_combination -this
  rw [he]
  exact_mod_cast h

/-! ### Congruence lemmas on integers -/

theorem sq_odd (s : ℤ) (h : s % 2 = 1) : ∃ r, s ^ 2 = 8 * r + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, k * (k + 1) = 2 * j := by
    obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
    exact ⟨j, by rw [hj]; ring⟩
  exact ⟨j, by linear_combination 4 * hj⟩

theorem sq_mod_eight (w : ℤ) : w ^ 2 % 8 = 0 ∨ w ^ 2 % 8 = 1 ∨ w ^ 2 % 8 = 4 := by
  have : w % 8 = 0 ∨ w % 8 = 1 ∨ w % 8 = 2 ∨ w % 8 = 3 ∨ w % 8 = 4 ∨ w % 8 = 5 ∨ w % 8 = 6 ∨
    w % 8 = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-- `s` odd and `t` even: the value is `d` modulo 8. -/
theorem core_even (d A' e s t W : ℤ) (hs : s % 2 = 1) (ht : t % 2 = 0)
    (h : (8 : ℤ) ∣ d * s ^ 4 + 2 * A' * s ^ 2 * t ^ 2 + e * t ^ 4 - W ^ 2) :
    d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 4 := by
  obtain ⟨r, hr⟩ := sq_odd s hs
  obtain ⟨q, rfl⟩ : ∃ q, t = 2 * q := ⟨t / 2, by omega⟩
  obtain ⟨m, hm⟩ := h
  have : d = W ^ 2 + 8 * (m - d * (8 * r ^ 2 + 2 * r) - A' * s ^ 2 * q ^ 2 - 2 * e * q ^ 4) := by
    linear_combination hm - d * (s ^ 2 + 8 * r + 1) * hr
  have := sq_mod_eight W
  omega

theorem core_Ta_table : ∀ i j W : ZMod 16,
    4 * i + 4 * j + 4 + 4 * (4 * i * j + 3 * i + 3 * j + 2) ^ 2
      - 4 * (4 * i * j + 3 * i + 3 * j + 2) ≠ W ^ 2 := by
  decide +kernel

theorem core_Ta (N d e s t W : ℤ) (hde : d * e = 4 * N + 1) (hd : d % 4 = 3)
    (hst : s % 2 = 1 ∨ t % 2 = 1)
    (h : (16 : ℤ) ∣ d * s ^ 4 + 2 * (2 * N ^ 2 - 2 * N - 1) * s ^ 2 * t ^ 2 + e * t ^ 4 - W ^ 2) :
    False := by
  obtain ⟨i, rfl⟩ : ∃ i, d = 4 * i + 3 := ⟨d / 4, by omega⟩
  have he : e % 4 = 3 := by
    have h1 : 4 * (i * e) + 3 * e = 4 * N + 1 := by linear_combination hde
    omega
  obtain ⟨j, rfl⟩ : ∃ j, e = 4 * j + 3 := ⟨e / 4, by omega⟩
  have h8 := dvd_trans (by norm_num : (8 : ℤ) ∣ 16) h
  rcases Int.emod_two_eq_zero_or_one s with hs | hs
  · have := core_even (4 * j + 3) (2 * N ^ 2 - 2 * N - 1) (4 * i + 3) t s W (by omega) hs
      (by convert h8 using 1; ring)
    omega
  rcases Int.emod_two_eq_zero_or_one t with ht | ht
  · have := core_even (4 * i + 3) (2 * N ^ 2 - 2 * N - 1) (4 * j + 3) s t W hs ht h8
    omega
  obtain ⟨r, hr⟩ := sq_odd s hs
  obtain ⟨q, hq⟩ := sq_odd t ht
  have hN : N = 4 * i * j + 3 * i + 3 * j + 2 := by linarith
  have h1 : (16 : ℤ) ∣ 4 * i + 4 * j + 4 + 4 * N ^ 2 - 4 * N - W ^ 2 := by
    obtain ⟨m, hm⟩ := h
    refine ⟨m - (4 * i + 3) * (4 * r ^ 2 + r) - (4 * j + 3) * (4 * q ^ 2 + q)
      - (2 * N ^ 2 - 2 * N - 1) * (8 * r * q + r + q), ?_⟩
    have e1 : s ^ 4 = (8 * r + 1) ^ 2 := by rw [← hr]; ring
    have e2 : t ^ 4 = (8 * q + 1) ^ 2 := by rw [← hq]; ring
    rw [e1, e2, hr, hq] at hm
    linear_combination hm
  rw [hN] at h1
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).2 (by exact_mod_cast h1)
  push_cast at h2
  exact core_Ta_table i j W (sub_eq_zero.1 h2)

theorem sq_dvd_of (k d W : ℤ) (hk : IsCoprime (k ^ 2) d) (h : k ^ 2 ∣ d * W ^ 2) : k ∣ W :=
  (Int.pow_dvd_pow_iff two_ne_zero).1 (hk.dvd_of_dvd_mul_left h)

theorem core_Tb (N d e s t W : ℤ) (hde : d * e = 4 * N + 1) (hN : N % 2 = 0) (hN2 : N % 8 ≠ 2)
    (hd : d % 8 = 5) (hst : s % 2 = 1 ∨ t % 2 = 1)
    (h : (256 : ℤ) ∣ d * s ^ 4 + 2 * (2 * N ^ 2 - 2 * N - 1) * s ^ 2 * t ^ 2 + e * t ^ 4 - W ^ 2) :
    False := by
  obtain ⟨i, hi⟩ : ∃ i, d = 8 * i + 5 := ⟨d / 8, by omega⟩
  have he : e % 8 = 5 := by
    have h1 : 8 * (i * e) + 5 * e = 4 * N + 1 := by rw [hi] at hde; linear_combination hde
    omega
  have h8 := dvd_trans (by norm_num : (8 : ℤ) ∣ 256) h
  rcases Int.emod_two_eq_zero_or_one s with hs | hs
  · have := core_even e (2 * N ^ 2 - 2 * N - 1) d t s W (by omega) hs
      (by convert h8 using 1; ring)
    omega
  rcases Int.emod_two_eq_zero_or_one t with ht | ht
  · have := core_even d (2 * N ^ 2 - 2 * N - 1) e s t W hs ht h8
    omega
  obtain ⟨r, hr⟩ := sq_odd s hs
  obtain ⟨q, hq⟩ := sq_odd t ht
  obtain ⟨m, hm⟩ := h
  -- the identity d F = X^2 - c t^4
  obtain ⟨X, hX⟩ : ∃ X, X = d * s ^ 2 + (2 * N ^ 2 - 2 * N - 1) * t ^ 2 := ⟨_, rfl⟩
  have key : d * W ^ 2 = X ^ 2 - 4 * N ^ 3 * (N - 2) * t ^ 4 - 256 * (d * m) := by
    rw [hX]; linear_combination (-d) * hm + t ^ 4 * hde
  have hc2 : IsCoprime (2 : ℤ) d := ⟨-(4 * i + 2), 1, by rw [hi]; ring⟩
  rw [hr, hq, hi] at hX
  rcases (by omega : N % 4 = 0 ∨ N % 8 = 6) with h4 | h6
  · obtain ⟨k, rfl⟩ : ∃ k, N = 4 * k := ⟨N / 4, by omega⟩
    obtain ⟨x, rfl⟩ : ∃ x, X = 4 * (2 * x + 1) :=
      ⟨(8 * i + 5) * r + i + (32 * k ^ 2 - 8 * k - 1) * q + 4 * k ^ 2 - k, by rw [hX]; ring⟩
    have h16 : (4 : ℤ) ^ 2 ∣ d * W ^ 2 :=
      ⟨(2 * x + 1) ^ 2 - 32 * k ^ 3 * (2 * k - 1) * t ^ 4 - 16 * (d * m), by rw [key]; ring⟩
    have hc4 : IsCoprime ((4 : ℤ) ^ 2) d := by
      have := (hc2.pow_left (m := 4)); norm_num at this ⊢; exact this
    obtain ⟨w, rfl⟩ := sq_dvd_of 4 d W hc4 h16
    have h2 : d * w ^ 2 = (2 * x + 1) ^ 2 - 32 * k ^ 3 * (2 * k - 1) * t ^ 4 - 16 * (d * m) := by
      apply mul_left_cancel₀ (by norm_num : (16 : ℤ) ≠ 0)
      linear_combination key
    obtain ⟨y, hy⟩ := sq_odd (2 * x + 1) (by omega)
    have h3 : 5 * w ^ 2 = 1 + 8 * (y - 4 * k ^ 3 * (2 * k - 1) * t ^ 4 - 2 * (d * m) - i * w ^ 2) := by
      rw [hy] at h2
      linear_combination h2 - w ^ 2 * hi
    have := sq_mod_eight w
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, N = 8 * k + 6 := ⟨N / 8, by omega⟩
    obtain ⟨x, rfl⟩ : ∃ x, X = 8 * x :=
      ⟨(8 * i + 5) * r + i + (2 * (8 * k + 6) ^ 2 - 2 * (8 * k + 6) - 1) * q
        + 16 * k ^ 2 + 22 * k + 8, by rw [hX]; ring⟩
    have h64 : (8 : ℤ) ^ 2 ∣ d * W ^ 2 :=
      ⟨x ^ 2 - 2 * ((4 * k + 3) ^ 3 * (2 * k + 1) * t ^ 4) - 4 * (d * m), by rw [key]; ring⟩
    have hc8 : IsCoprime ((8 : ℤ) ^ 2) d := by
      have := (hc2.pow_left (m := 6)); norm_num at this ⊢; exact this
    obtain ⟨w, rfl⟩ := sq_dvd_of 8 d W hc8 h64
    have h2 : d * w ^ 2 = x ^ 2 - 2 * ((4 * k + 3) ^ 3 * (2 * k + 1) * t ^ 4) - 4 * (d * m) := by
      apply mul_left_cancel₀ (by norm_num : (64 : ℤ) ≠ 0)
      linear_combination key
    have hodd : ((4 * k + 3) ^ 3 * (2 * k + 1) * t ^ 4) % 2 = 1 := by
      apply Int.odd_iff.1
      have a1 : Odd (4 * k + 3) := ⟨2 * k + 1, by ring⟩
      have a2 : Odd (2 * k + 1) := ⟨k, by ring⟩
      exact ((a1.pow).mul a2).mul (Int.odd_iff.2 ht).pow
    have h3 : 5 * w ^ 2 = x ^ 2 - 2 * ((4 * k + 3) ^ 3 * (2 * k + 1) * t ^ 4)
        - 4 * (d * m) - 8 * (i * w ^ 2) := by
      linear_combination h2 - w ^ 2 * hi
    have := sq_mod_eight w
    have := sq_mod_eight x
    omega

theorem core_P (p : ℕ) [Fact p.Prime] (N d e s t W : ℤ) (hde : d * e = 4 * N + 1)
    (hpN : (p : ℤ) ∣ N) (hd : J(d | p) = -1) (hst : ¬ ((p : ℤ) ∣ s ∧ (p : ℤ) ∣ t))
    (h : (p : ℤ) ∣ d * s ^ 4 + 2 * (2 * N ^ 2 - 2 * N - 1) * s ^ 2 * t ^ 2 + e * t ^ 4 - W ^ 2) :
    False := by
  have h1 : (p : ℤ) ∣ (d * s ^ 2 - t ^ 2) ^ 2 - d * W ^ 2 := by
    have : (d * s ^ 2 - t ^ 2) ^ 2 - d * W ^ 2
        = d * (d * s ^ 4 + 2 * (2 * N ^ 2 - 2 * N - 1) * s ^ 2 * t ^ 2 + e * t ^ 4 - W ^ 2)
          - N * (4 * (N - 1) * d * s ^ 2 * t ^ 2 + 4 * t ^ 4) := by
      linear_combination (-t ^ 4) * hde
    rw [this]
    exact dvd_sub (h.mul_left _) (hpN.mul_right _)
  have h2 := (jacobiSym.prime_dvd_of_eq_neg_one hd h1).1
  have h3 : (p : ℤ) ∣ t ^ 2 - d * s ^ 2 := by
    have := (dvd_neg (α := ℤ)).2 h2
    convert this using 1; ring
  have h4 := jacobiSym.prime_dvd_of_eq_neg_one hd h3
  exact hst ⟨h4.2, h4.1⟩

/-! ### Lemmas 3.1, 3.3, 3.5 -/

/-- Lemma 3.1. -/
theorem no_point_d_3_mod_4 (N d : ℤ) (hdn : d ∣ 4 * N + 1) (hd : d % 4 = 3) :
    ¬ LocallySoluble 2 N d := by
  intro h
  obtain ⟨e, he⟩ := hdn
  obtain ⟨s, t, W, hst, hW⟩ := reduce 2 4 N d e he.symm h
  exact core_Ta N d e s t W he.symm hd (by omega) (by exact_mod_cast hW)

/-- Lemma 3.3, and also `N = 6 (mod 8)` (Proposition 3.4). -/
theorem no_point_d_5_mod_8 (N d : ℤ) (hN : N % 8 = 0 ∨ N % 8 = 4 ∨ N % 8 = 6)
    (hdn : d ∣ 4 * N + 1) (hd : d % 8 = 5) : ¬ LocallySoluble 2 N d := by
  intro h
  obtain ⟨e, he⟩ := hdn
  obtain ⟨s, t, W, hst, hW⟩ := reduce 2 8 N d e he.symm h
  exact core_Tb N d e s t W he.symm (by omega) (by omega) hd (by omega) (by exact_mod_cast hW)

/-- Lemma 3.5. -/
theorem no_point_at_odd_prime (p : ℕ) [Fact p.Prime] (N d : ℤ) (hpN : (p : ℤ) ∣ N)
    (hdn : d ∣ 4 * N + 1) (hd : legendreSym p d = -1) : ¬ LocallySoluble p N d := by
  intro h
  obtain ⟨e, he⟩ := hdn
  obtain ⟨s, t, W, hst, hW⟩ := reduce p 1 N d e he.symm h
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    intro h1
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast h1))
  refine core_P p N d e s t W he.symm hpN (by rw [← jacobiSym.legendreSym.to_jacobiSym]; exact hd)
    ?_ (by simpa using hW)
  rintro ⟨h1, h2⟩
  rcases hst with rfl | rfl
  · exact hp1 h1
  · exact hp1 h2

/-! ### The Jacobi symbol (not printed; the formal proof of Theorem 3.7 uses it) -/

/-- The value of the Jacobi symbol `(d/M)`, with `N = 2^a M`, `M` odd, and `d = -D`, stated in
README.md. -/
theorem jacobi_formula (a M D : ℕ) (hM : Odd M) (hD : Odd D) (hdvd : D ∣ 4 * (2 ^ a * M) + 1) :
    (D % 4 = 1 → J(-(D : ℤ) | M) = J(-1 | M) * J(2 | D) ^ a) ∧
    (D % 4 = 3 → J(-(D : ℤ) | M) = -J(2 | D) ^ a) := by
  have hsq : J(2 | D) ^ a * J(2 | D) ^ a = 1 := by
    have : J(2 | D) ^ 2 = 1 := jacobiSym.sq_one (by
      rw [Int.gcd_comm]; simpa [Int.gcd] using hD.coprime_two_right)
    rw [← mul_pow, ← pow_two, this, one_pow]
  have h1 : J(((4 * (2 ^ a * M) : ℕ) : ℤ) | D) = J(-1 | D) := by
    apply jacobiSym.mod_left'
    have h : (D : ℤ) ∣ -1 - ((4 * (2 ^ a * M) : ℕ) : ℤ) := by
      have h0 : (D : ℤ) ∣ ((4 * (2 ^ a * M) + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hdvd
      have := (dvd_neg (α := ℤ)).2 h0
      convert this using 1
      push_cast; ring
    exact Int.modEq_iff_dvd.2 h
  have h2 : J(((4 * (2 ^ a * M) : ℕ) : ℤ) | D) = J(2 | D) ^ a * J(M | D) := by
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.at_four hD, one_mul, jacobiSym.mul_left, jacobiSym.pow_left]
  have h3 : J(M | D) = J(2 | D) ^ a * J(-1 | D) := by
    rw [← h1, h2, ← mul_assoc, hsq, one_mul]
  constructor
  · intro hD1
    have h4 : J(-1 | D) = 1 := by
      rw [jacobiSym.at_neg_one hD, ZMod.χ₄_nat_one_mod_four hD1]
    rw [jacobiSym.neg _ hM, ← jacobiSym.at_neg_one hM,
      jacobiSym.quadratic_reciprocity_one_mod_four hD1 hM, h3, h4, mul_one]
  · intro hD3
    have h4 : J(-1 | D) = -1 := by
      rw [jacobiSym.at_neg_one hD, ZMod.χ₄_nat_three_mod_four hD3]
    have hM2 := Nat.odd_iff.1 hM
    rcases (by omega : M % 4 = 1 ∨ M % 4 = 3) with hM1 | hM3
    · rw [jacobiSym.neg _ hM, ZMod.χ₄_nat_one_mod_four hM1, one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' hD hM1, h3, h4]
      ring
    · rw [jacobiSym.neg _ hM, ZMod.χ₄_nat_three_mod_four hM3,
        jacobiSym.quadratic_reciprocity_three_mod_four hD3 hM3, h3, h4]
      ring

/-- The consequence of `jacobi_formula` that the formal proof of Theorem 3.7 uses: a prime of `N` at which `d` is a nonresidue. -/
theorem exists_nonresidue_prime (N d : ℤ) (hN : 1 ≤ N) (hd : d < 0) (hdn : d ∣ 4 * N + 1)
    (hcase : (N % 2 = 1 ∧ d % 4 = 1) ∨ d % 8 = 1) :
    ∃ (p : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧ (p : ℤ) ∣ N ∧ legendreSym p d = -1 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n := ⟨N.toNat, by omega⟩
  obtain ⟨D, rfl⟩ : ∃ D : ℕ, d = -(D : ℤ) := ⟨d.natAbs, by omega⟩
  obtain ⟨a, M, hM, hn⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  have hD3 : D % 4 = 3 := by omega
  have hDodd : Odd D := Nat.odd_iff.2 (by omega)
  have hdvd : D ∣ 4 * (2 ^ a * M) + 1 := by
    rw [← hn]
    have := (neg_dvd (α := ℤ)).1 hdn
    exact_mod_cast this
  have hJ := (jacobi_formula a M D hM hDodd hdvd).2 hD3
  have hone : J(2 | D) ^ a = 1 := by
    rcases hcase with ⟨h1, _⟩ | h1
    · have ha : a = 0 := by
        by_contra hne
        obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        rw [pow_succ] at hn
        have : n = 2 * (2 ^ b * M) := by rw [hn]; ring
        omega
      rw [ha, pow_zero]
    · have h7 : D % 8 = 7 := by omega
      have : J(2 | D) = 1 := by
        rw [jacobiSym.at_two hDodd, ZMod.χ₈_nat_eq_if_mod_eight]
        simp [h7, Nat.odd_iff.1 hDodd]
      rw [this, one_pow]
  rw [hone] at hJ
  obtain ⟨p, hp, hpM, hpJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, ⟨hp⟩, ?_, ?_, ?_⟩
  · rintro rfl
    have := Nat.odd_iff.1 hM
    omega
  · rw [hn]
    exact_mod_cast hpM.mul_left _
  · rw [jacobiSym.legendreSym.to_jacobiSym]; exact hpJ

/-! ### Theorem 3.7 -/

/-- Theorem 3.7 for `N` not `2 (mod 8)`, with the place named (not printed): for `N >= 1`, `N` not `2 (mod 8)` and `d < 0` a
squarefree divisor of `4N+1`, the quartic has no point over `Q_2` if `d = 3 (mod 4)`, or `N` is
even and `d = 5 (mod 8)`; otherwise it has none over `Q_p` for an odd prime `p` dividing `N`
with `(d/p) = -1`. -/
theorem theorem_A (N d : ℤ) (hN : 1 ≤ N) (h2 : N % 8 ≠ 2) (hd : d < 0) (_hsq : Squarefree d)
    (hdn : d ∣ 4 * N + 1) :
    ((d % 4 = 3 ∨ (N % 2 = 0 ∧ d % 8 = 5)) → ¬ LocallySoluble 2 N d) ∧
    (¬ (d % 4 = 3 ∨ (N % 2 = 0 ∧ d % 8 = 5)) →
      ∃ (p : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧ (p : ℤ) ∣ N ∧ legendreSym p d = -1 ∧
        ¬ LocallySoluble p N d) := by
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact no_point_d_3_mod_4 N d hdn h
    · exact no_point_d_5_mod_8 N d (by omega) hdn h'
  · intro h
    have hodd : d % 2 = 1 := by
      obtain ⟨e, he⟩ := hdn
      by_contra hc
      obtain ⟨i, rfl⟩ : ∃ i, d = 2 * i := ⟨d / 2, by omega⟩
      have : 4 * N + 1 = 2 * (i * e) := by rw [he]; ring
      omega
    obtain ⟨p, hp, hp2, hpN, hpd⟩ := exists_nonresidue_prime N d hN hd hdn (by omega)
    exact ⟨p, hp, hp2, hpN, hpd, no_point_at_odd_prime p N d hpN hdn hpd⟩

/-- Theorem 3.7 for `N` not `2 (mod 8)`. -/
theorem theorem_A_exists (N d : ℤ) (hN : 1 ≤ N) (h2 : N % 8 ≠ 2) (hd : d < 0)
    (hsq : Squarefree d) (hdn : d ∣ 4 * N + 1) :
    ¬ LocallySoluble 2 N d ∨ ∃ (p : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧ (p : ℤ) ∣ N ∧
      ¬ LocallySoluble p N d := by
  obtain ⟨h1, h3⟩ := theorem_A N d hN h2 hd hsq hdn
  by_cases h : d % 4 = 3 ∨ (N % 2 = 0 ∧ d % 8 = 5)
  · exact Or.inl (h1 h)
  · obtain ⟨p, hp, hp2, hpN, _, hs⟩ := h3 h
    exact Or.inr ⟨p, hp, hp2, hpN, hs⟩

/-- Theorem 3.7 for `N = 2 (mod 8)`, without the statement on `v_2(N - 2)`: only the class
`d = 5 (mod 8)` survives. -/
theorem theorem_A_class (N d : ℤ) (hN : 1 ≤ N) (h2 : N % 8 = 2) (hd : d < 0)
    (_hsq : Squarefree d) (hdn : d ∣ 4 * N + 1) (hs2 : LocallySoluble 2 N d)
    (hsp : ∀ (p : ℕ) (_ : Fact p.Prime), p ≠ 2 → (p : ℤ) ∣ N → LocallySoluble p N d) :
    d % 8 = 5 := by
  have h3 : d % 4 ≠ 3 := fun h => no_point_d_3_mod_4 N d hdn h hs2
  have hodd : d % 2 = 1 := by
    obtain ⟨e, he⟩ := hdn
    by_contra hc
    obtain ⟨i, rfl⟩ : ∃ i, d = 2 * i := ⟨d / 2, by omega⟩
    have : 4 * N + 1 = 2 * (i * e) := by rw [he]; ring
    omega
  by_contra h5
  obtain ⟨p, hp, hp2, hpN, hpd⟩ :=
    exists_nonresidue_prime N d hN hd hdn (Or.inr (by omega))
  exact no_point_at_odd_prime p N d hpN hdn hpd (hsp p hp hp2 hpN)

/-! ### Theorem A -/

/-- The cubic: `x, y, z` positive with `(x+y+z)(xy+yz+zx) = (4N+1)xyz`. -/
def OnCubic (N x y z : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ (x + y + z) * (x * y + y * z + z * x) = (4 * N + 1) * (x * y * z)

theorem cubic_of_ratio (N a b c : ℤ) (h : HasRatio N a b c) :
    OnCubic N (b + c - a) (c + a - b) (a + b - c) := by
  obtain ⟨_, _, _, hx, hy, hz, h⟩ := h
  exact ⟨hx, hy, hz, by linear_combination 4 * h⟩

theorem one_le_of_cubic (N x y z : ℤ) (h : OnCubic N x y z) : 1 ≤ N := by
  obtain ⟨hx, hy, hz, h⟩ := h
  have h1 : 4 * N * (x * y * z) = (x + y) * (y + z) * (z + x) := by linear_combination -h
  have h2 : 0 < 4 * N * (x * y * z) := by rw [h1]; positivity
  have h3 : 0 < x * y * z := by positivity
  by_contra hc
  have h4 := mul_nonpos_of_nonpos_of_nonneg (by omega : 4 * N ≤ 0) h3.le
  omega

/-- A point of the cubic gives an integer point on the descent quartic of the class of
`-(xy+yz+zx)`. -/
theorem quartic_of_cubic (N x y z d : ℤ) (h : OnCubic N x y z) (hd : Squarefree d) (k : ℚ)
    (hk : (-(x * y + y * z + z * x) : ℚ) = d * k ^ 2) :
    d < 0 ∧ d ∣ 4 * N + 1 ∧ ∃ e s t W : ℤ, d * e = 4 * N + 1 ∧ 0 < s ∧ IsCoprime s t ∧
      W ^ 2 = d * s ^ 4 + 2 * (2 * N ^ 2 - 2 * N - 1) * s ^ 2 * t ^ 2 + e * t ^ 4 := by
  obtain ⟨hx, hy, hz, h⟩ := h
  have hxQ : (0 : ℚ) < x := by exact_mod_cast hx
  have hyQ : (0 : ℚ) < y := by exact_mod_cast hy
  have hzQ : (0 : ℚ) < z := by exact_mod_cast hz
  have hneg : (d : ℚ) * k ^ 2 < 0 := by
    rw [← hk]
    have : (0 : ℚ) < x * y + y * z + z * x := by positivity
    linarith
  have hk0 : k ≠ 0 := by rintro rfl; simp at hneg
  have hdneg : d < 0 := by
    by_contra hc
    push Not at hc
    have : (0 : ℚ) ≤ d := by exact_mod_cast hc
    nlinarith [mul_nonneg this (sq_nonneg k)]
  have hP := (point_on_curve N x y z hxQ hyQ hzQ (by exact_mod_cast h)).2
  have hu : -((x : ℚ) * y + y * z + z * x) / y ^ 2 = d * (|k| / y) ^ 2 := by
    rw [hk, div_pow, sq_abs, mul_div_assoc]
  rw [hu] at hP
  have hr : 0 < |k| / y := div_pos (abs_pos.2 hk0) hyQ
  obtain ⟨hdB, W, hW, _⟩ := descent_class (2 * (2 * N ^ 2 - 2 * N - 1)) (4 * N + 1) d (by omega) hd
    _ _ hr (by rw [hP]; push_cast; ring)
  refine ⟨hdneg, hdB, (4 * N + 1) / d, _, _, W, Int.mul_ediv_cancel' hdB, Rat.num_pos.2 hr, ?_, hW⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  simpa [Int.gcd] using (|k| / y).reduced

/-- Theorem A on the cubic. `d` is the squarefree part of `-(xy+yz+zx)`; as `k` is rational, it is
the same class for every rational multiple of `(x, y, z)`. -/
theorem theorem_B_cubic (N x y z : ℤ) (h : OnCubic N x y z) :
    N % 8 = 2 ∧ ∀ (d : ℤ) (k : ℚ), Squarefree d → (-(x * y + y * z + z * x) : ℚ) = d * k ^ 2 →
      d < 0 ∧ d ∣ 4 * N + 1 ∧ d % 8 = 5 := by
  have hN := one_le_of_cubic N x y z h
  have hsol : ∀ (d : ℤ) (k : ℚ), Squarefree d →
      (-(x * y + y * z + z * x) : ℚ) = d * k ^ 2 → d < 0 ∧ d ∣ 4 * N + 1 ∧
      ∀ (p : ℕ) (_ : Fact p.Prime), LocallySoluble p N d := by
    intro d k hd hk
    obtain ⟨h1, h2, e, s, t, W, hde, hs, _, hW⟩ := quartic_of_cubic N x y z d h hd k hk
    exact ⟨h1, h2, fun p _ => soluble_of_int p N d e s t W hde hs.ne' hW⟩
  have h8 : N % 8 = 2 := by
    by_contra hne
    have hS : 0 < x * y + y * z + z * x := by
      obtain ⟨hx, hy, hz, _⟩ := h
      positivity
    obtain ⟨d, b, hd, _, hdb⟩ :=
      exists_squarefree_part (-(x * y + y * z + z * x)) (by omega)
    obtain ⟨h1, h2, h3⟩ := hsol d b hd (by exact_mod_cast hdb)
    rcases theorem_A_exists N d hN hne h1 hd h2 with h4 | ⟨p, hp, _, _, h4⟩
    · exact h4 (h3 2 _)
    · exact h4 (h3 p hp)
  refine ⟨h8, fun d k hd hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hsol d k hd hk
  exact ⟨h1, h2, theorem_A_class N d hN h8 h1 hd h2 (h3 2 _) (fun p hp _ _ => h3 p hp)⟩

theorem mod_eight_of_primes (n : ℕ) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 7) : n % 8 = 1 ∨ n % 8 = 7 := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => left; rfl
  | prime p hp => exact h p hp dvd_rfl
  | mul a b iha ihb =>
    have ha := iha (left_ne_zero_of_mul hn) (fun p hp hpa => h p hp (hpa.mul_right _))
    have hb := ihb (right_ne_zero_of_mul hn) (fun p hp hpb => h p hp (hpb.mul_left _))
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [Nat.mul_mod, ha, hb]

/-- Theorem A (the answer to MacLeod's question): if a triangle with integer sides has `R/r = N` an
integer, then `N = 2 (mod 8)`. The squarefree part `d` of `-(xy+yz+zx)`, where `x = b+c-a`,
`y = c+a-b`, `z = a+b-c`, is negative, divides `4N+1` and is `5 (mod 8)`; so `4N+1` has a
positive divisor `3 (mod 8)` and a prime factor that is `3` or `5 (mod 8)`. -/
theorem theorem_B (N a b c : ℤ) (h : HasRatio N a b c) :
    N % 8 = 2 ∧
    (∀ (d : ℤ) (k : ℚ), Squarefree d →
      (-(((b + c - a) * (c + a - b) + (c + a - b) * (a + b - c)
        + (a + b - c) * (b + c - a) : ℤ) : ℚ)) = d * k ^ 2 →
      d < 0 ∧ d ∣ 4 * N + 1 ∧ d % 8 = 5) ∧
    (∃ d m : ℤ, Squarefree d ∧ 0 < m ∧
      -((b + c - a) * (c + a - b) + (c + a - b) * (a + b - c)
        + (a + b - c) * (b + c - a)) = d * m ^ 2) ∧
    (∃ D : ℤ, 0 < D ∧ D ∣ 4 * N + 1 ∧ D % 8 = 3) ∧
    (∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ 4 * N + 1 ∧ (q % 8 = 3 ∨ q % 8 = 5)) := by
  have hC := cubic_of_ratio N a b c h
  obtain ⟨h8, hcl⟩ := theorem_B_cubic N _ _ _ hC
  have hS : 0 < (b + c - a) * (c + a - b) + (c + a - b) * (a + b - c)
      + (a + b - c) * (b + c - a) := by
    obtain ⟨hx, hy, hz, _⟩ := hC
    positivity
  obtain ⟨d, m, hd, hm, hdm⟩ := exists_squarefree_part
    (-((b + c - a) * (c + a - b) + (c + a - b) * (a + b - c)
        + (a + b - c) * (b + c - a))) (by omega)
  obtain ⟨h1, h2, h3⟩ := hcl d m hd (by exact_mod_cast hdm)
  refine ⟨h8, fun d k hd hk => hcl d k hd (by rw [← hk]; push_cast; ring), ⟨d, m, hd, hm, hdm⟩,
    ⟨-d, by omega, (neg_dvd (α := ℤ)).2 h2, by omega⟩, ?_⟩
  by_contra hno
  push Not at hno
  have hn2 : (d.natAbs : ℤ) ∣ 4 * N + 1 := Int.natAbs_dvd.2 h2
  have := mod_eight_of_primes d.natAbs (by omega) (by
    intro p hp hpd
    have hpn : (p : ℤ) ∣ 4 * N + 1 := (Int.natCast_dvd_natCast.2 hpd).trans hn2
    have h4 := hno p hp hpn
    have h5 : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · omega
      · exact h
    omega)
  omega

/-- Control: the definition of `LocallySoluble` can hold. The triangle `(11, 39, 49)` with
`N = 26` gives the class `d = -35`, which has points at every prime. -/
theorem control_26 : HasRatio 26 11 39 49 ∧
    ∀ (p : ℕ) (_ : Fact p.Prime), LocallySoluble p 26 (-35) := by
  have h : HasRatio 26 11 39 49 := by unfold HasRatio; norm_num
  refine ⟨h, fun p _ => ?_⟩
  have hsq : Squarefree (-35 : ℤ) := by
    rw [← Int.squarefree_natAbs]
    exact (Nat.squarefree_mul (m := 5) (n := 7) (by norm_num)).2
      ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩
  obtain ⟨_, _, e, s, t, W, hde, hs, _, hW⟩ :=
    quartic_of_cubic 26 _ _ _ (-35) (cubic_of_ratio _ _ _ _ h) hsq 7 (by norm_num)
  exact soluble_of_int p 26 (-35) e s t W hde hs.ne' hW

/-! ### Theorem B -/

/-- `d W^2 = X^2 - 2^(2m+1) k` has no integer solution with `d = 5 (mod 8)` and `k` odd. -/
theorem no_odd_power (d k : ℤ) (hd : d % 8 = 5) (hk : k % 2 = 1) :
    ∀ (m : ℕ) (W X : ℤ), d * W ^ 2 ≠ X ^ 2 - 2 ^ (2 * m + 1) * k := by
  obtain ⟨i, rfl⟩ : ∃ i, d = 8 * i + 5 := ⟨d / 8, by omega⟩
  intro m
  induction m with
  | zero =>
    intro W X h
    have h1 : 5 * W ^ 2 + 8 * (i * W ^ 2) = X ^ 2 - 2 * k := by linear_combination h
    have := sq_mod_eight W
    have := sq_mod_eight X
    omega
  | succ m ih =>
    intro W X h
    have h1 : 5 * W ^ 2 + 8 * (i * W ^ 2) = X ^ 2 - 8 * (2 ^ (2 * m) * k) := by
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, pow_add] at h
      linear_combination h
    have hW : W % 2 = 0 := by
      by_contra hc
      obtain ⟨r, hr⟩ := sq_odd W (by omega)
      have := sq_mod_eight X
      omega
    have hX : X % 2 = 0 := by
      by_contra hc
      obtain ⟨r, hr⟩ := sq_odd X (by omega)
      have := sq_mod_eight W
      omega
    obtain ⟨w, rfl⟩ : ∃ w, W = 2 * w := ⟨W / 2, by omega⟩
    obtain ⟨x, rfl⟩ : ∃ x, X = 2 * x := ⟨X / 2, by omega⟩
    apply ih w x
    apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add] at h
    linear_combination h

/-- Theorem B on the cubic. -/
theorem v2_odd_cubic (N x y z : ℤ) (hN : 3 ≤ N) (h : OnCubic N x y z) :
    Odd (padicValInt 2 (N - 2)) := by
  obtain ⟨h8, hcl⟩ := theorem_B_cubic N x y z h
  have hS : 0 < x * y + y * z + z * x := by
    obtain ⟨hx, hy, hz, _⟩ := h
    positivity
  obtain ⟨d, b, hd, _, hdb⟩ :=
    exists_squarefree_part (-(x * y + y * z + z * x)) (by omega)
  have hdbQ : (-(x * y + y * z + z * x) : ℚ) = d * (b : ℚ) ^ 2 := by exact_mod_cast hdb
  obtain ⟨-, -, hd5⟩ := hcl d b hd hdbQ
  obtain ⟨_, _, e, s, t, W, hde, _, hcop, hW⟩ := quartic_of_cubic N x y z d h hd b hdbQ
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  obtain ⟨j, hj⟩ := hodd
  -- N - 2 = 2^(2j) m with m odd
  obtain ⟨m, hm⟩ : (2 : ℤ) ^ (j + j) ∣ N - 2 := by
    rw [← hj]; exact_mod_cast padicValInt_dvd (p := 2) (N - 2)
  have hmodd : m % 2 = 1 := by
    by_contra hc
    obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
    have h1 : ((2 : ℕ) : ℤ) ^ (j + j + 1) ∣ N - 2 := ⟨m', by rw [hm]; push_cast; ring⟩
    rw [padicValInt_dvd_iff] at h1
    omega
  obtain ⟨n, hn⟩ : ∃ n, N = 2 * n := ⟨N / 2, by omega⟩
  have hnodd : n % 2 = 1 := by omega
  obtain ⟨i, hi⟩ : ∃ i, d = 8 * i + 5 := ⟨d / 8, by omega⟩
  have he : e % 8 = 5 := by
    have h1 : 8 * (i * e) + 5 * e = 4 * N + 1 := by rw [hi] at hde; linear_combination hde
    omega
  rcases Int.emod_two_eq_zero_or_one s with hs | hs
  · have ht : t % 2 = 1 := by
      by_contra hc
      have := hcop.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hs)
        (Int.dvd_of_emod_eq_zero (by omega : t % 2 = 0))
      exact absurd (Int.isUnit_iff.1 this) (by norm_num)
    have := core_even e (2 * N ^ 2 - 2 * N - 1) d t s W ht hs
      ⟨0, by rw [hW]; ring⟩
    omega
  rcases Int.emod_two_eq_zero_or_one t with ht | ht
  · have := core_even d (2 * N ^ 2 - 2 * N - 1) e s t W hs ht ⟨0, by rw [hW]; ring⟩
    omega
  refine no_odd_power d (n ^ 3 * m * t ^ 4) hd5 ?_ (j + 2) W
    (d * s ^ 2 + (2 * N ^ 2 - 2 * N - 1) * t ^ 2) ?_
  · exact Int.odd_iff.1 (((Int.odd_iff.2 hnodd).pow.mul (Int.odd_iff.2 hmodd)).mul
      (Int.odd_iff.2 ht).pow)
  · have h1 : d * W ^ 2 = (d * s ^ 2 + (2 * N ^ 2 - 2 * N - 1) * t ^ 2) ^ 2
        - 4 * N ^ 3 * (N - 2) * t ^ 4 := by
      linear_combination d * hW + t ^ 4 * hde
    have h2 : 4 * N ^ 3 * (N - 2) = 2 ^ (2 * (j + 2) + 1) * (n ^ 3 * m) := by
      rw [hm, hn, show 2 * (j + 2) + 1 = (j + j) + 5 by ring, pow_add]; ring
    rw [h1, h2]; ring

/-- Theorem B: if a triangle with integer sides has `R/r = N` an integer, `N >= 3`, then the
2-adic valuation of `N - 2` is odd. -/
theorem v2_odd (N a b c : ℤ) (hN : 3 ≤ N) (h : HasRatio N a b c) :
    Odd (padicValInt 2 (N - 2)) :=
  v2_odd_cubic N _ _ _ hN (cubic_of_ratio N a b c h)

/-- Theorem B, the form with `n = (x+y+z)(1/x+1/y+1/z)`: if `n = 1 (mod 4)` and `n >= 13`, then
`n = 9 (mod 32)` and the 2-adic valuation of `n - 9` is odd. -/
theorem v2_odd_sum (n x y z : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hn : 13 ≤ n)
    (hn4 : n % 4 = 1)
    (h : (n : ℚ) = (x + y + z) * (1 / x + 1 / y + 1 / z)) :
    n % 32 = 9 ∧ Odd (padicValInt 2 (n - 9)) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = 4 * N + 1 := ⟨n / 4, by omega⟩
  have hC : OnCubic N x y z := by
    refine ⟨hx, hy, hz, ?_⟩
    have hxQ : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
    have hyQ : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
    have hzQ : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
    have h1 : ((x : ℚ) + y + z) * (x * y + y * z + z * x) = (4 * N + 1) * (x * y * z) := by
      push_cast at h
      rw [h]
      field_simp
      ring
    exact_mod_cast h1
  have h8 := (theorem_B_cubic N x y z hC).1
  have hv := v2_odd_cubic N x y z (by omega) hC
  refine ⟨by omega, ?_⟩
  have e1 : padicValInt 2 (4 * N + 1 - 9) = 2 + padicValInt 2 (N - 2) := by
    rw [show 4 * N + 1 - 9 = (2 : ℤ) ^ 2 * (N - 2) by ring,
      padicValInt.mul (by norm_num) (by omega)]
    congr 1
    rw [padicValInt, Int.natAbs_pow]
    exact Nat.multiplicity_prime_pow 2
  rw [e1]
  exact Nat.even_add.not.2 (by simpa using hv) |> Nat.not_even_iff_odd.1

/-- The classes `18 (mod 32)` and `66 (mod 128)` of `N`, excluded by Theorem B. -/
theorem excluded_classes (N a b c : ℤ) (hN : 3 ≤ N) (h : HasRatio N a b c) :
    N % 32 ≠ 18 ∧ N % 128 ≠ 66 := by
  have hv := v2_odd N a b c hN h
  have key : ∀ (k : ℕ), (2 : ℤ) ^ k ∣ N - 2 → ¬ (2 : ℤ) ^ (k + 1) ∣ N - 2 →
      padicValInt 2 (N - 2) = k := by
    intro k h1 h2
    have h1' := (padicValInt_dvd_iff (p := 2) k (N - 2)).1 (by exact_mod_cast h1)
    have h2' := (padicValInt_dvd_iff (p := 2) (k + 1) (N - 2)).not.1 (by exact_mod_cast h2)
    omega
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [key 4 (by norm_num; omega) (by norm_num; omega)] at hv
    exact absurd hv (by decide)
  · rw [key 6 (by norm_num; omega) (by norm_num; omega)] at hv
    exact absurd hv (by decide)

end HC07

#print axioms HC07.ratio_iff
#print axioms HC07.point_on_curve
#print axioms HC07.descent
#print axioms HC07.no_point_d_3_mod_4
#print axioms HC07.no_point_d_5_mod_8
#print axioms HC07.no_point_at_odd_prime
#print axioms HC07.jacobi_formula
#print axioms HC07.theorem_A
#print axioms HC07.theorem_A_exists
#print axioms HC07.theorem_A_class
#print axioms HC07.theorem_B
#print axioms HC07.theorem_B_cubic
#print axioms HC07.control_26
#print axioms HC07.v2_odd
#print axioms HC07.v2_odd_sum
#print axioms HC07.excluded_classes

#print axioms HC07.cubic_of_ratio
#print axioms HC07.descent_class
#print axioms HC07.no_odd_power
#print axioms HC07.v2_odd_cubic
