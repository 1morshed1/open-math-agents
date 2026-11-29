import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2
import Mathlib
-- Reused unchanged from the merged proof proofs/Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R2.H1.lean (identical statement); only the
-- import and the target namespace are renamed. All credit to its author.

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R2.H1
-- Credit: @weed1231
-- The rounding argument is also used in our four-term companion proof.

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2.H1 := by
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have hc := Nat.ceil_lt_add_one hx0
  push_cast
  linarith
