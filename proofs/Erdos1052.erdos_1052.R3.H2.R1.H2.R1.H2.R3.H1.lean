import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3
import Mathlib
-- Reused unchanged from the merged proof proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H1.lean (identical statement); only the
-- import and the target namespace are renamed. All credit to its author.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3.H1 := by
  intro p e
  exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
