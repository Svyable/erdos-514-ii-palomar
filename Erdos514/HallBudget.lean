module

public import Mathlib

/-! L11: assemble an integrable singular budget and a uniform regular
exceptional set into a bad-ray bound. Independent of the particular
circle model, Blaschke factorization, or maximal covering proof.
The zero branch is explicit; Real.log 0 never represents a deficit. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace Erdos514.HallBudget

/-- Outer-measure version of Markov plus union bound. Neither the bad
set nor the exceptional set needs to be measurable. -/
theorem bad_measure_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J : X → ℝ≥0∞) (bad E : Set X) {t A D : ℝ≥0∞}
    (hJ : AEMeasurable J μ) (ht : t ≠ 0) (htt : t ≠ ⊤)
    (hA : (∫⁻ x, J x ∂μ) ≤ A) (hD : μ E ≤ D)
    (hcover : ∀ x ∈ bad, x ∉ E → t ≤ J x) :
    μ bad ≤ A / t + D := by
  have hsub : bad ⊆ {x | t ≤ J x} ∪ E := by
    intro x hx
    by_cases he : x ∈ E
    · exact Or.inr he
    · exact Or.inl (hcover x hx he)
  calc
    μ bad ≤ μ ({x | t ≤ J x} ∪ E) := measure_mono hsub
    _ ≤ μ {x | t ≤ J x} + μ E := measure_union_le _ _
    _ ≤ A / t + D := add_le_add
      ((meas_ge_le_lintegral_div hJ ht htt).trans (by gcongr)) hD

/-- A strict modulus event implies a strict log-deficit event only
when the modulus is positive. Same real algebra as HallL5L0.deficitGt_iff. -/
theorem log_gt_of_modulus_lt {B L m : ℝ} (hB : 0 < B) (hm : 0 < m)
    (h : m < B * Real.exp (-L)) : L < Real.log (B/m) := by
  rw [Real.lt_log_iff_exp_lt (div_pos hB hm), lt_div_iff₀ hm]
  have hmul := mul_lt_mul_of_pos_left h (Real.exp_pos L)
  have he : Real.exp L * Real.exp (-L) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    Real.exp L * m < Real.exp L * (B * Real.exp (-L)) := hmul
    _ = B := by rw [← mul_assoc, mul_comm (Real.exp L) B, mul_assoc, he, mul_one]

/-- L11 strict modulus assembly. J pays for singular kernels, including
zeros (or those directions may be included in E). Off E, the regular
potential costs at most L/2 uniformly for every radial time in I.
The measure bound is independent of the radial index type. -/
theorem strict_modulus_bad_le {X R : Type*} [MeasurableSpace X]
    (μ : Measure X) (m : X → R → ℝ) (I : Set R)
    (J : X → ℝ≥0∞) (E : Set X) {B L : ℝ} {A D : ℝ≥0∞}
    (hB : 0 < B) (hL : 0 < L)
    (hm : ∀ x r, r ∈ I → 0 ≤ m x r)
    (hJ : AEMeasurable J μ)
    (hA : (∫⁻ x, J x ∂μ) ≤ A) (hD : μ E ≤ D)
    (hzero : ∀ x r, r ∈ I → x ∉ E → m x r = 0 → J x = ⊤)
    (hlog : ∀ x r, r ∈ I → x ∉ E → 0 < m x r →
      ENNReal.ofReal (Real.log (B / m x r)) ≤ J x + ENNReal.ofReal (L/2)) :
    μ {x | ∃ r ∈ I, m x r < B * Real.exp (-L)} ≤
      A / ENNReal.ofReal (L/2) + D := by
  have hhalf : 0 < L/2 := by positivity
  apply bad_measure_le μ J _ E hJ (ENNReal.ofReal_ne_zero_iff.mpr hhalf)
    ENNReal.ofReal_ne_top hA hD
  intro x hx he
  obtain ⟨r, hr, hbad⟩ := hx
  by_cases hz : m x r = 0
  · rw [hzero x r hr he hz]
    exact le_top
  · have hp : 0 < m x r := lt_of_le_of_ne (hm x r hr) (Ne.symm hz)
    have hl := log_gt_of_modulus_lt hB hp hbad
    have hlt : ENNReal.ofReal L < ENNReal.ofReal (Real.log (B / m x r)) :=
      (ENNReal.ofReal_lt_ofReal_iff (hL.trans hl)).2 hl
    by_contra hn
    have hle : J x ≤ ENNReal.ofReal (L/2) := (lt_of_not_ge hn).le
    have hadd : ENNReal.ofReal (L/2) + ENNReal.ofReal (L/2) = ENNReal.ofReal L := by
      rw [← ENNReal.ofReal_add hhalf.le hhalf.le]
      congr 1 <;> ring
    exact (not_lt_of_ge ((hlog x r hr he hp).trans
      ((add_le_add_left hle _).trans_eq hadd))) hlt

end Erdos514.HallBudget

#print axioms Erdos514.HallBudget.bad_measure_le
#print axioms Erdos514.HallBudget.log_gt_of_modulus_lt
#print axioms Erdos514.HallBudget.strict_modulus_bad_le
