import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1

-- Step Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1.H1.R1
-- Credit: @1morshed1

/-!
In a quadratic field there are at most `a + 1` ideals of norm `p ^ a`.

Let `O` be the ring of integers, so `N((p)) = p ^ 2`, and fix a maximal ideal `P ∋ p`, of norm
`p ^ f` with `f ≥ 1`. Then:

* If a second maximal ideal `Q ∋ p` exists, `P ⊓ Q = P Q` contains `(p)`. Both norms are at least
  `p` and their product divides `p ^ 2`, so `N(Q) = p` and `P Q = (p)`.
* At most one ideal `J` of norm `p ^ b` is not contained in `P`. If `b > 0`, `J` lies in some
  maximal `Q ∋ p` with `Q ≠ P`. Every such `J'` is coprime to `P ^ b` and contains
  `p ^ b = P ^ b Q ^ b`, so it contains `Q ^ b`. Both have norm `p ^ b`, so `J' = Q ^ b`.
* An ideal of norm `p ^ a` inside `P` is `P I'` with `N(I') = p ^ (a - f)`, and `I'` determines
  it. So `I ↦ (I / P or none)` injects into `Option {I' // N(I') = p ^ (a - f)}`. Strong induction
  on `a` gives `a + 1`.
-/

namespace OMA.IdealCountPrimePow
open NumberField Ideal

variable {O : Type*} [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]
  [CharZero O]

omit [Module.Finite ℤ O] [CharZero O] in
theorem eq_of_le_of_absNorm_eq {I J : Ideal O} (h : I ≤ J) (hn : absNorm I = absNorm J)
    (h0 : absNorm I ≠ 0) : I = J := by
  obtain ⟨K, rfl⟩ := Ideal.dvd_iff_le.mpr h
  rw [map_mul] at hn h0
  have hJ : absNorm J ≠ 0 := left_ne_zero_of_mul h0
  have hK : absNorm K = 1 := by
    have : absNorm J * absNorm K = absNorm J * 1 := by rw [mul_one]; exact hn
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hJ) this
  rw [absNorm_eq_one_iff.mp hK, mul_top]

omit [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [CharZero O] in
theorem sup_eq_top_of_not_le {P J : Ideal O} (hP : P.IsMaximal) (h : ¬ J ≤ P) : J ⊔ P = ⊤ := by
  by_contra hne
  exact h (le_sup_left.trans (hP.eq_of_le hne le_sup_right).symm.le)

variable {p : ℕ} (hp : p.Prime) (hN : absNorm (span {(p : O)}) = p ^ 2)
include hp hN

omit [Module.Finite ℤ O] [CharZero O] in
theorem absNorm_of_mem {M : Ideal O} (hM : M.IsMaximal) (hpM : (p : O) ∈ M) :
    ∃ f, 1 ≤ f ∧ absNorm M = p ^ f := by
  have h := absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem M).mpr hpM)
  rw [hN, Nat.dvd_prime_pow hp] at h
  obtain ⟨f, -, hf⟩ := h
  refine ⟨f, Nat.pos_of_ne_zero fun h0 => hM.ne_top ?_, hf⟩
  rw [h0, pow_zero, absNorm_eq_one_iff] at hf
  exact hf

omit [Module.Finite ℤ O] [CharZero O] in
theorem mul_eq_span {P Q : Ideal O} (hP : P.IsMaximal) (hQ : Q.IsMaximal) (hpP : (p : O) ∈ P)
    (hpQ : (p : O) ∈ Q) (hPQ : P ≠ Q) : absNorm Q = p ∧ P * Q = span {(p : O)} := by
  have hcop : P ⊔ Q = ⊤ := by
    rw [sup_comm]
    exact sup_eq_top_of_not_le hP fun h => hPQ (hQ.eq_of_le hP.ne_top h).symm
  have hle : span {(p : O)} ≤ P * Q := by
    rw [mul_eq_inf_of_coprime hcop]
    exact le_inf ((span_singleton_le_iff_mem _).mpr hpP) ((span_singleton_le_iff_mem _).mpr hpQ)
  have hdvd := absNorm_dvd_absNorm_of_le hle
  rw [hN, map_mul] at hdvd
  obtain ⟨f, hf1, hf⟩ := absNorm_of_mem hp hN hP hpP
  obtain ⟨g, hg1, hg⟩ := absNorm_of_mem hp hN hQ hpQ
  have hp1 := hp.two_le
  have hpf : p ≤ absNorm P := hf ▸ Nat.le_self_pow (by omega) p
  have hpg : p ≤ absNorm Q := hg ▸ Nat.le_self_pow (by omega) p
  have hle2 := Nat.le_of_dvd (by positivity) hdvd
  have hprod : absNorm P * absNorm Q = p ^ 2 := by
    refine le_antisymm hle2 ?_
    rw [sq]; exact Nat.mul_le_mul hpf hpg
  refine ⟨?_, ?_⟩
  · rw [sq] at hprod; nlinarith
  · refine (eq_of_le_of_absNorm_eq hle ?_ ?_).symm
    · rw [hN, map_mul, hprod]
    · rw [hN]; positivity

omit [Module.Finite ℤ O] [CharZero O] in
/-- At most one ideal of norm `p ^ b` is not contained in `P`. -/
theorem unique_not_le {P : Ideal O} (hP : P.IsMaximal) (hpP : (p : O) ∈ P) (b : ℕ)
    (J J' : Ideal O) (hJ : absNorm J = p ^ b) (hJ' : absNorm J' = p ^ b) (hJP : ¬ J ≤ P)
    (hJ'P : ¬ J' ≤ P) : J = J' := by
  by_cases htop : J = ⊤
  · have hb : p ^ b = 1 := by rw [← hJ, htop, absNorm_top]
    rw [htop, eq_comm, ← absNorm_eq_one_iff, hJ', hb]
  obtain ⟨Q, hQ, hJQ⟩ := Ideal.exists_le_maximal J htop
  have hpQ : (p : O) ∈ Q := by
    have : ((p ^ b : ℕ) : O) ∈ J := by rw [← hJ]; exact absNorm_mem J
    push_cast at this
    exact hQ.isPrime.mem_of_pow_mem b (hJQ this)
  have hPQ : P ≠ Q := fun h => hJP (h ▸ hJQ)
  obtain ⟨hNQ, hmul⟩ := mul_eq_span hp hN hP hQ hpP hpQ hPQ
  have key : ∀ J'' : Ideal O, absNorm J'' = p ^ b → ¬ J'' ≤ P → J'' = Q ^ b := by
    intro J'' hn hle
    have hcop : J'' ⊔ P ^ b = ⊤ := by
      have h1 : IsCoprime J'' P := Ideal.isCoprime_iff_sup_eq.mpr (sup_eq_top_of_not_le hP hle)
      exact Ideal.isCoprime_iff_sup_eq.mp h1.pow_right
    have hmem : ((p : O) ^ b) ∈ J'' := by
      have : ((p ^ b : ℕ) : O) ∈ J'' := by rw [← hn]; exact absNorm_mem J''
      exact_mod_cast this
    have hQle : Q ^ b ≤ J'' := by
      calc Q ^ b = Q ^ b * (J'' ⊔ P ^ b) := by rw [hcop, mul_top]
        _ = Q ^ b * J'' ⊔ Q ^ b * P ^ b := Ideal.mul_sup _ _ _
        _ ≤ J'' := by
          refine sup_le Ideal.mul_le_right ?_
          rw [← mul_pow, mul_comm, hmul, span_singleton_pow, span_singleton_le_iff_mem]
          exact hmem
    refine (eq_of_le_of_absNorm_eq hQle ?_ ?_).symm
    · rw [map_pow, hNQ, hn]
    · rw [map_pow, hNQ]; exact pow_ne_zero _ hp.ne_zero
  rw [key J hJ hJP, key J' hJ' hJ'P]

theorem card_le (P : Ideal O) (hP : P.IsMaximal) (hpP : (p : O) ∈ P) (a : ℕ) :
    Nat.card {I : Ideal O // absNorm I = p ^ a} ≤ a + 1 := by
  classical
  obtain ⟨f, hf1, hf⟩ := absNorm_of_mem hp hN hP hpP
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · calc Nat.card {I : Ideal O // absNorm I = p ^ 0} ≤ Nat.card Unit :=
          Nat.card_le_card_of_injective (fun _ => ()) fun x y _ => Subtype.ext (by
            have hx : absNorm x.1 = 1 := by simpa using x.2
            have hy : absNorm y.1 = 1 := by simpa using y.2
            rw [absNorm_eq_one_iff] at hx hy
            rw [hx, hy])
      _ = 0 + 1 := by simp
  have hq : ∀ I : Ideal O, I ≤ P → ∃ I', I = P * I' := fun I h => Ideal.dvd_iff_le.mpr h
  choose q hq using hq
  have hnq : ∀ (I : {I : Ideal O // absNorm I = p ^ a}) (h : I.1 ≤ P),
      absNorm (q I.1 h) = p ^ (a - f) := by
    intro I h
    have h1 : p ^ a = p ^ f * absNorm (q I.1 h) := by rw [← hf, ← map_mul, ← hq I.1 h, I.2]
    have hfa : f ≤ a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ⟨_, h1⟩
    have h2 : p ^ f * absNorm (q I.1 h) = p ^ f * p ^ (a - f) := by
      rw [← h1, ← pow_add, Nat.add_sub_cancel' hfa]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos f) h2
  let g : {I : Ideal O // absNorm I = p ^ a} → Option {I : Ideal O // absNorm I = p ^ (a - f)} :=
    fun I => if h : I.1 ≤ P then some ⟨q I.1 h, hnq I h⟩ else none
  have hg : Function.Injective g := by
    intro x y hxy
    by_cases hx : x.1 ≤ P <;> by_cases hy : y.1 ≤ P
    · simp only [g, dif_pos hx, dif_pos hy, Option.some.injEq, Subtype.mk.injEq] at hxy
      exact Subtype.ext (by rw [hq x.1 hx, hq y.1 hy, hxy])
    · simp only [g, dif_pos hx, dif_neg hy, reduceCtorEq] at hxy
    · simp only [g, dif_neg hx, dif_pos hy, reduceCtorEq] at hxy
    · exact Subtype.ext (unique_not_le hp hN hP hpP a x.1 y.1 x.2 y.2 hx hy)
  have hfin : Finite {I : Ideal O // absNorm I = p ^ (a - f)} :=
    (Ideal.finite_setOfPred_absNorm_eq (S := O) _).to_subtype
  calc Nat.card {I : Ideal O // absNorm I = p ^ a}
      ≤ Nat.card (Option {I : Ideal O // absNorm I = p ^ (a - f)}) :=
        Nat.card_le_card_of_injective g hg
    _ = Nat.card {I : Ideal O // absNorm I = p ^ (a - f)} + 1 := Finite.card_option
    _ ≤ a - f + 1 + 1 := by gcongr; exact ih (a - f) (by omega)
    _ ≤ a + 1 := by omega

end OMA.IdealCountPrimePow

open NumberField Ideal in
theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro K _ _ hK p a hp
  have hN : absNorm (span {(p : 𝓞 K)}) = p ^ 2 := by
    rw [absNorm_span_natCast, RingOfIntegers.rank, hK]
  have hne : span {(p : 𝓞 K)} ≠ ⊤ := by
    intro h
    rw [h, absNorm_top] at hN
    have := hp.one_lt
    have : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero this
    omega
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  exact OMA.IdealCountPrimePow.card_le hp hN P hP
    ((span_singleton_le_iff_mem P).mp hle) a
