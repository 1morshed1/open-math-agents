import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1

-- Step Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H2.R1.H1.R1
-- Credit: @1morshed1

/-!
The number of ideals of norm `n` is multiplicative in `n`.

For coprime `m` and `n`, the map `(I, J) ↦ I * J` is a bijection from pairs of ideals of norms
`m` and `n` to ideals of norm `m * n`. Its inverse is `L ↦ (L ⊔ (m), L ⊔ (n))`. Since `m ∈ I` and
`n ∈ J`, and `(m) ⊔ (n) = ⊤`, we have `I * J ⊔ (m) = I`. Conversely `m n ∈ L` gives
`(L ⊔ (m)) (L ⊔ (n)) = L`. The norms of `L ⊔ (m)` and `L ⊔ (n)` divide powers of `m` and `n`
and multiply to `m n`, so they are `m` and `n`.
-/

namespace OMA.IdealCountMul
open NumberField Ideal

variable {O : Type*} [CommRing O]

theorem span_sup_span_eq_top {m n : ℕ} (hmn : m.Coprime n) :
    span {(m : O)} ⊔ span {(n : O)} = ⊤ := by
  have h : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hmn
  have h' : IsCoprime (m : O) (n : O) := by simpa using h.map (Int.castRingHom O)
  rw [← Ideal.isCoprime_iff_sup_eq, Ideal.isCoprime_span_singleton_iff]
  exact h'

theorem mul_sup_span_eq {m n : ℕ} (hmn : m.Coprime n) (I J : Ideal O) (hm : (m : O) ∈ I)
    (hn : (n : O) ∈ J) : I * J ⊔ span {(m : O)} = I := by
  have htop : J ⊔ span {(m : O)} = ⊤ := by
    rw [eq_top_iff, ← span_sup_span_eq_top (O := O) hmn]
    exact sup_le le_sup_right (((span_singleton_le_iff_mem _).mpr hn).trans le_sup_left)
  refine le_antisymm (sup_le Ideal.mul_le_left ((span_singleton_le_iff_mem _).mpr hm)) ?_
  calc I = I * (J ⊔ span {(m : O)}) := by rw [htop, mul_top]
    _ = I * J ⊔ I * span {(m : O)} := Ideal.mul_sup _ _ _
    _ ≤ I * J ⊔ span {(m : O)} := sup_le_sup_left Ideal.mul_le_right _

theorem sup_mul_sup_eq {m n : ℕ} (hmn : m.Coprime n) (L : Ideal O) (hL : ((m * n : ℕ) : O) ∈ L) :
    (L ⊔ span {(m : O)}) * (L ⊔ span {(n : O)}) = L := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
    rw [span_singleton_mul_span_singleton, span_singleton_le_iff_mem]
    exact_mod_cast hL
  · calc L = L * (span {(m : O)} ⊔ span {(n : O)}) := by rw [span_sup_span_eq_top hmn, mul_top]
      _ = L * span {(m : O)} ⊔ L * span {(n : O)} := Ideal.mul_sup _ _ _
      _ ≤ _ := sup_le (by rw [mul_comm]; exact mul_mono le_sup_right le_sup_left)
          (mul_mono le_sup_left le_sup_right)

theorem eq_of_mul_eq {a b m n d : ℕ} (hmn : m.Coprime n) (hab : a * b = m * n)
    (ha : a ∣ m ^ d) (hb : b ∣ n ^ d) : a = m ∧ b = n := by
  have ha' : a ∣ m := (Nat.Coprime.coprime_dvd_left ha (hmn.pow_left d)).dvd_of_dvd_mul_right
    (by rw [← hab]; exact dvd_mul_right a b)
  have hb' : b ∣ n := (Nat.Coprime.coprime_dvd_left hb (hmn.symm.pow_left d)).dvd_of_dvd_mul_left
    (by rw [← hab]; exact dvd_mul_left b a)
  obtain ⟨c, rfl⟩ := ha'
  obtain ⟨c', rfl⟩ := hb'
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0
    simp only [zero_mul, Nat.coprime_zero_left, mul_eq_one] at hmn
    simp [hmn.2]
  rcases Nat.eq_zero_or_pos b with h1 | h1
  · subst h1
    simp only [zero_mul, Nat.coprime_zero_right, mul_eq_one] at hmn
    simp [hmn.2]
  have : a * b * (c * c') = a * b * 1 := by rw [mul_one]; linarith [hab]
  have hcc := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos h0 h1) this
  rw [mul_eq_one] at hcc
  simp [hcc.1, hcc.2]

variable [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]

omit [Module.Finite ℤ O] in
theorem mem_of_absNorm_eq {k : ℕ} (I : Ideal O) (h : absNorm I = k) : (k : O) ∈ I := by
  rw [← h]; exact absNorm_mem I

theorem absNorm_dvd_pow {m : ℕ} (I : Ideal O) (hm : (m : O) ∈ I) :
    absNorm I ∣ m ^ Module.finrank ℤ O := by
  have h := absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem I).mpr hm)
  rw [absNorm_span_singleton, show (m : O) = algebraMap ℤ O m by simp,
    Algebra.norm_algebraMap] at h
  simpa [Int.natAbs_pow] using h

theorem absNorm_sup {m n : ℕ} (hmn : m.Coprime n) (L : Ideal O) (hL : absNorm L = m * n) :
    absNorm (L ⊔ span {(m : O)}) = m ∧ absNorm (L ⊔ span {(n : O)}) = n := by
  have hmem : ((m * n : ℕ) : O) ∈ L := by rw [← hL]; exact absNorm_mem L
  refine eq_of_mul_eq hmn ?_ (absNorm_dvd_pow _ (mem_sup_right (mem_span_singleton_self _)))
    (absNorm_dvd_pow _ (mem_sup_right (mem_span_singleton_self _)))
  rw [← map_mul, sup_mul_sup_eq hmn L hmem, hL]

theorem card_mul {m n : ℕ} (hmn : m.Coprime n) :
    Nat.card {I : Ideal O // absNorm I = m * n} =
      Nat.card {I : Ideal O // absNorm I = m} * Nat.card {I : Ideal O // absNorm I = n} := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun L => (⟨L.1 ⊔ span {(m : O)}, (absNorm_sup hmn L.1 L.2).1⟩,
        ⟨L.1 ⊔ span {(n : O)}, (absNorm_sup hmn L.1 L.2).2⟩)
      invFun := fun x => ⟨x.1.1 * x.2.1, by rw [map_mul, x.1.2, x.2.2]⟩
      left_inv := fun L => Subtype.ext (sup_mul_sup_eq hmn L.1 (mem_of_absNorm_eq L.1 L.2))
      right_inv := fun x => ?_ }
  have hm : (m : O) ∈ x.1.1 := mem_of_absNorm_eq x.1.1 x.1.2
  have hn : (n : O) ∈ x.2.1 := mem_of_absNorm_eq x.2.1 x.2.2
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact mul_sup_span_eq hmn _ _ hm hn
  · change x.1.1 * x.2.1 ⊔ span {(n : O)} = x.2.1
    rw [mul_comm]
    exact mul_sup_span_eq hmn.symm _ _ hn hm

end OMA.IdealCountMul

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 :=
  fun _ _ _ _ _ hmn => OMA.IdealCountMul.card_mul hmn
