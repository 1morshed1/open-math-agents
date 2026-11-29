import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1

/-! The case `d = 1` of the relative residue bound: `K` imaginary quadratic, `F = ℚ`.

With `F` of degree one, `|D_F| = 1`, the regulators are `1`, `w_F = 2` and `w_K ≥ 2`, so the
analytic class number formula gives `res ζ_F = h_F ≥ 1` and `res ζ_K ≤ π h_K / √|D_K|`. Every
ideal class has an ideal of norm at most the Minkowski bound `B = (2 / π) √|D_K|`, so `h_K` is at
most the number of ideals of norm `≤ B`. Counting ideals of norm `n` by at most `σ₀(n)`, and
`∑_{n ≤ X} σ₀(n) ≤ X (1 + log X)`, gives `res ζ_K ≤ 2 (1 + log B) ≤ e · log |D_K|`, using
`|D_K| ≥ 3`. The two hypotheses are the ideal-counting facts used:

* `H1`: in a quadratic field there are at most `a + 1` ideals of norm `p ^ a`;
* `H2`: the number of ideals of norm `n` is multiplicative in `n`.
-/
namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1
open NumberField Real Module Filter Topology Ideal InfinitePlace Units Algebra
open scoped NumberField nonZeroDivisors

/-- A degree-one number field is `ℚ`, so its discriminant is `1`. -/
theorem abs_discr_of_finrank_eq_one (F : Type*) [Field F] [NumberField F]
    (h : finrank ℚ F = 1) : |(discr F : ℝ)| = 1 := by
  have hsurj : Function.Surjective (algebraMap ℚ F) := by
    intro w
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : F) one_ne_zero).mp h w
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact hc⟩
  let e : ℚ ≃+* F := RingEquiv.ofBijective (algebraMap ℚ F) ⟨(algebraMap ℚ F).injective, hsurj⟩
  rw [← discr_eq_discr_of_ringEquiv ℚ e, Rat.numberField_discr]
  simp

theorem rank_eq_zero_of_finrank_eq_one (F : Type*) [Field F] [NumberField F]
    (h : finrank ℚ F = 1) : Units.rank F = 0 := by
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [h] at h2
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

theorem regulator_eq_one_of_rank_eq_zero (F : Type*) [Field F] [NumberField F]
    (h : Units.rank F = 0) : Units.regulator F = 1 := by
  have hc : Fintype.card (InfinitePlace F) ≤ 1 := by
    have : 0 < Fintype.card (InfinitePlace F) := Fintype.card_pos
    rw [Units.rank] at h; omega
  have hs : ∀ a b : InfinitePlace F, a = b := Fintype.card_le_one_iff.mp hc
  have : IsEmpty {w : InfinitePlace F // w ≠ Units.dirichletUnitTheorem.w₀} :=
    ⟨fun w => w.2 (hs _ _)⟩
  rw [Units.regulator_eq_det']
  simp [Matrix.det_isEmpty]

/-- Ideals of prime-power norm in a quadratic field: at most `a + 1` of norm `p ^ a`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
    ∀ p a : ℕ, p.Prime → Nat.card {I : Ideal (𝓞 K) // absNorm I = p ^ a} ≤ a + 1

/-- The number of ideals of norm `n` is multiplicative in `n`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m n : ℕ), m.Coprime n →
    Nat.card {I : Ideal (𝓞 K) // absNorm I = m * n} =
      Nat.card {I : Ideal (𝓞 K) // absNorm I = m} * Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

theorem card_le_sigma (h1 : H1) (h2 : H2) (K : Type) [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) (n : ℕ) :
    0 < n → Nat.card {I : Ideal (𝓞 K) // absNorm I = n} ≤ ArithmeticFunction.sigma 0 n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p a hp ha =>
    intro _
    rw [ArithmeticFunction.sigma_zero_apply_prime_pow hp]
    exact h1 K hK p a hp
  | zero => intro h; omega
  | one =>
    intro _
    simp
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [h2 K a b hab, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab]
    exact Nat.mul_le_mul (iha (by omega)) (ihb (by omega))

theorem sum_sigma_le (X : ℕ) :
    ((∑ n ∈ Finset.Ioc 0 X, ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ≤ X * (1 + Real.log X) := by
  have hdiv : ∀ n ∈ Finset.Ioc 0 X, ArithmeticFunction.sigma 0 n =
      ∑ k ∈ Finset.Ioc 0 X, if k ∣ n then 1 else 0 := by
    intro n hn
    rw [ArithmeticFunction.sigma_zero_apply, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext k
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    constructor
    · rintro ⟨hk, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hk hn.1, (Nat.le_of_dvd hn.1 hk).trans hn.2⟩, hk⟩
    · rintro ⟨-, hk⟩
      exact ⟨hk, hn.1.ne'⟩
  rw [Finset.sum_congr rfl hdiv, Finset.sum_comm]
  have hk : ∀ k ∈ Finset.Ioc 0 X, (∑ n ∈ Finset.Ioc 0 X, if k ∣ n then 1 else 0) = X / k := by
    intro k _
    rw [Finset.sum_boole, Nat.cast_id, Nat.Ioc_filter_dvd_card_eq_div]
  rw [Finset.sum_congr rfl hk]
  calc ((∑ k ∈ Finset.Ioc 0 X, X / k : ℕ) : ℝ)
      ≤ ∑ k ∈ Finset.Ioc 0 X, (X : ℝ) / k := by
        push_cast
        exact Finset.sum_le_sum fun k _ => Nat.cast_div_le
    _ = X * (harmonic X : ℝ) := by
        have hI : Finset.Icc 1 X = Finset.Ioc 0 X := by ext; simp; omega
        rw [harmonic_eq_sum_Icc, hI]
        push_cast
        rw [Finset.mul_sum]
        simp [div_eq_mul_inv]
    _ ≤ X * (1 + Real.log X) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log X) (Nat.cast_nonneg _)

/-- If every ideal class contains an ideal of norm at most `B`, then `h_K` is bounded by the
number of nonzero ideals of norm at most `B`. -/
theorem classNumber_le_sum (K : Type) [Field K] [NumberField K] (B : ℝ)
    (hB : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ B) :
    classNumber K ≤ ∑ n ∈ Finset.Ioc 0 ⌊B⌋₊, Nat.card {I : Ideal (𝓞 K) // absNorm I = n} := by
  set X := ⌊B⌋₊
  choose I hIC hIn using hB
  have hmem : ∀ C, absNorm (I C : Ideal (𝓞 K)) ∈ Finset.Ioc 0 X := by
    intro C
    refine Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.le_floor (hIn C)⟩
    rw [absNorm_eq_zero_iff] at h0
    exact nonZeroDivisors.coe_ne_zero (I C) h0
  let f : ClassGroup (𝓞 K) → Σ n : Finset.Ioc 0 X, {J : Ideal (𝓞 K) // absNorm J = n} :=
    fun C => ⟨⟨_, hmem C⟩, ⟨I C, rfl⟩⟩
  have hf : Function.Injective f := by
    intro C C' h
    have : (I C : Ideal (𝓞 K)) = I C' := congrArg (fun x => (x.2 : Ideal (𝓞 K))) h
    rw [← hIC C, ← hIC C', Subtype.ext this]
  have hfin : ∀ n : Finset.Ioc 0 X, Finite {J : Ideal (𝓞 K) // absNorm J = n} := fun n =>
    (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) (n : ℕ)).to_subtype
  calc classNumber K = Nat.card (ClassGroup (𝓞 K)) := by rw [classNumber, Nat.card_eq_fintype_card]
    _ ≤ Nat.card (Σ n : Finset.Ioc 0 X, {J : Ideal (𝓞 K) // absNorm J = n}) :=
        Nat.card_le_card_of_injective f hf
    _ = _ := by
        rw [Nat.card_sigma]
        exact Finset.sum_coe_sort (Finset.Ioc 0 X) (fun n => Nat.card {J : Ideal (𝓞 K) // absNorm J = n})

/-- For `[F : ℚ] = 1` the residue of `ζ_F` is the class number, hence at least `1`. -/
theorem one_le_residue_of_finrank_eq_one (F : Type*) [Field F] [NumberField F]
    (h : finrank ℚ F = 1) : 1 ≤ dedekindZeta_residue F := by
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [h] at h2
  have hr1 : nrRealPlaces F = 1 := by omega
  have hr2 : nrComplexPlaces F = 0 := by omega
  have hw : torsionOrder F = 2 := Units.torsionOrder_eq_two_of_odd_finrank (by rw [h]; decide)
  rw [dedekindZeta_residue_def, hr1, hr2, hw, abs_discr_of_finrank_eq_one F h,
    regulator_eq_one_of_rank_eq_zero F (rank_eq_zero_of_finrank_eq_one F h)]
  have : (1 : ℝ) ≤ classNumber F := by exact_mod_cast classNumber_pos F
  simpa using this

/-- For an imaginary quadratic field, `res ζ_K ≤ π h_K / √|D_K|`. -/
theorem residue_le_of_quadratic (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : finrank ℚ K = 2) :
    dedekindZeta_residue K ≤ π * classNumber K / √|(discr K : ℝ)| := by
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hr1 : nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  rw [hK, hr1] at h2
  have hr2 : nrComplexPlaces K = 1 := by omega
  have hrank : Units.rank K = 0 := by
    rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hr1, hr2]
  have hw : (2 : ℝ) ≤ torsionOrder K := by
    obtain ⟨k, hk⟩ := Units.even_torsionOrder K
    have := Units.torsionOrder_pos K
    exact_mod_cast (show 2 ≤ torsionOrder K by omega)
  have hD : 0 < √|(discr K : ℝ)| := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast abs_pos.mpr (discr_ne_zero K)
  have hh : (0 : ℝ) ≤ classNumber K := Nat.cast_nonneg _
  rw [dedekindZeta_residue_def, hr1, hr2, regulator_eq_one_of_rank_eq_zero K hrank]
  rw [div_le_div_iff₀ (by positivity) hD]
  simp only [pow_zero, pow_one, one_mul, mul_one]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hh) hD.le) (sub_nonneg.mpr hw)]

/-- The class number of an imaginary quadratic field: `h_K ≤ X (1 + log X)` with
`X = ⌊(2 / π) √|D_K|⌋₊`. -/
theorem classNumber_le_of_quadratic (h1 : H1) (h2 : H2) (K : Type) [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : finrank ℚ K = 2) :
    (classNumber K : ℝ) ≤ ⌊2 / π * √|(discr K : ℝ)|⌋₊ * (1 + Real.log ⌊2 / π * √|(discr K : ℝ)|⌋₊) := by
  have hr2 : nrComplexPlaces K = 1 := by
    have h2 := InfinitePlace.card_add_two_mul_card_eq_rank K
    rw [hK, IsTotallyComplex.nrRealPlaces_eq_zero K] at h2; omega
  have hB : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      (absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ 2 / π * √|(discr K : ℝ)| := by
    intro C
    obtain ⟨I, hI, hn⟩ := exists_ideal_in_class_of_norm_le C
    refine ⟨I, hI, hn.trans (le_of_eq ?_)⟩
    rw [hr2, hK]
    norm_num
    ring
  have hc := classNumber_le_sum K _ hB
  have hs : ∑ n ∈ Finset.Ioc 0 ⌊2 / π * √|(discr K : ℝ)|⌋₊, Nat.card {I : Ideal (𝓞 K) // absNorm I = n}
      ≤ ∑ n ∈ Finset.Ioc 0 ⌊2 / π * √|(discr K : ℝ)|⌋₊, ArithmeticFunction.sigma 0 n :=
    Finset.sum_le_sum fun n hn => card_le_sigma h1 h2 K hK n (Finset.mem_Ioc.mp hn).1
  calc (classNumber K : ℝ) ≤ ((∑ n ∈ Finset.Ioc 0 ⌊2 / π * √|(discr K : ℝ)|⌋₊,
        ArithmeticFunction.sigma 0 n : ℕ) : ℝ) := by exact_mod_cast hc.trans hs
    _ ≤ _ := sum_sigma_le _

/-- `x (1 + log x) ≤ B (1 + log B)` for `x = ⌊B⌋₊` and `B ≥ 1`. -/
theorem floor_mul_le (B : ℝ) (hB : 1 ≤ B) :
    (⌊B⌋₊ : ℝ) * (1 + Real.log ⌊B⌋₊) ≤ B * (1 + Real.log B) := by
  have hX : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (by linarith)
  have hX1 : (1 : ℝ) ≤ ⌊B⌋₊ := by exact_mod_cast Nat.one_le_floor_iff _ |>.mpr hB
  have hl : Real.log ⌊B⌋₊ ≤ Real.log B := Real.log_le_log (by linarith) hX
  have hl0 : 0 ≤ Real.log ⌊B⌋₊ := Real.log_nonneg hX1
  nlinarith

/-- The numerical inequality closing the `d = 1` case. -/
theorem numeric (D : ℝ) (hD : 3 ≤ D) :
    2 * (1 + Real.log (2 / π * √D)) ≤ exp 1 * Real.log D := by
  have hpi3 := Real.pi_gt_three
  have hsD : 0 < √D := Real.sqrt_pos.mpr (by linarith)
  rw [Real.log_mul (by positivity) hsD.ne', Real.log_sqrt (by linarith),
    Real.log_div (by norm_num) Real.pi_pos.ne']
  have hlpi : Real.log 3 < Real.log π := Real.log_lt_log (by norm_num) hpi3
  have hl3D : Real.log 3 ≤ Real.log D := Real.log_le_log (by norm_num) hD
  have h23 : Real.log (2 / 3) ≤ 2 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h23
  have he := Real.exp_one_gt_d9
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  nlinarith

/-- A residue bound gives the bound on the Dirichlet series near `1`, up to every `ε`. -/
theorem eventually_of_residue_le (K F : Type*) [Field K] [NumberField K] [Field F]
    [NumberField F] (b : ℝ) (hb : dedekindZeta_residue K ≤ dedekindZeta_residue F * b)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s : ℝ in 𝓝[>] 1,
      ‖dedekindZeta K (s : ℂ)‖ ≤ ‖dedekindZeta F (s : ℂ)‖ * (b + ε) := by
  have hF := dedekindZeta_residue_pos F
  have hlt : dedekindZeta_residue K < dedekindZeta_residue F * (b + ε) := by nlinarith
  have lim := (OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1.tendsto_norm F).mul_const (b + ε)
  filter_upwards [(OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1.tendsto_norm K).eventually_lt lim hlt, self_mem_nhdsWithin]
    with s hs hs1
  have : 0 < s - 1 := by simp only [Set.mem_Ioi] at hs1; linarith
  rw [mul_assoc] at hs
  exact (lt_of_mul_lt_mul_left hs this.le).le

theorem main : H1 → H2 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ F d hd ε hε
  have hFK : finrank ℚ K = 2 := by
    rw [← Module.finrank_mul_finrank ℚ F K, IsQuadraticExtension.finrank_eq_two F K]
    change d * 2 = 2
    rw [hd]
  have hF : |(discr F : ℝ)| = 1 := abs_discr_of_finrank_eq_one F hd
  have hD3 : (3 : ℝ) ≤ |(discr K : ℝ)| := by
    have := abs_discr_gt_two (K := K) (by omega)
    have h3 : (3 : ℤ) ≤ |discr K| := by omega
    exact_mod_cast h3
  set D := |(discr K : ℝ)|
  rw [hd, hF]
  simp only [Nat.cast_one, mul_one, pow_one, div_one]
  refine eventually_of_residue_le K F _ ?_ ε hε
  have hsD : 0 < √D := Real.sqrt_pos.mpr (by linarith)
  have hB1 : 1 ≤ 2 / π * √D := by
    have : π / 2 ≤ √D := (Real.le_sqrt (by positivity) (by linarith)).mpr
      (by nlinarith [Real.pi_lt_d2, Real.pi_pos])
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; linarith
  have hres := residue_le_of_quadratic K hFK
  have hcl := classNumber_le_of_quadratic h1 h2 K hFK
  have hfl := floor_mul_le _ hB1
  have hnum := numeric D hD3
  have hF1 := one_le_residue_of_finrank_eq_one F hd
  have hlogD : 0 ≤ exp 1 * Real.log D := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ D by linarith); positivity
  have hK : dedekindZeta_residue K ≤ 2 * (1 + Real.log (2 / π * √D)) := by
    refine hres.trans ?_
    rw [div_le_iff₀ hsD]
    calc π * classNumber K ≤ π * (2 / π * √D * (1 + Real.log (2 / π * √D))) :=
          mul_le_mul_of_nonneg_left (hcl.trans hfl) Real.pi_pos.le
      _ = 2 * (1 + Real.log (2 / π * √D)) * √D := by field_simp
  calc dedekindZeta_residue K ≤ exp 1 * Real.log D := hK.trans hnum
    _ ≤ _ := by
      rw [show 2 * (exp 1 * Real.log D / 2) = exp 1 * Real.log D by ring]
      exact le_mul_of_one_le_left hlogD hF1

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1
