module

public import RarePoissonEntropyMellin
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RarePoissonIntensity

/-- Literal sigma-finite Lévy intensity on positive jump sizes. -/
noncomputable def intensity (k R : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun x => ENNReal.ofReal (R*x^(-1-k)))

instance (k R : ℝ) : SigmaFinite (intensity k R) := by
  unfold intensity
  infer_instance

theorem intensity_apply (k R : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    intensity k R s = ∫⁻ x in s ∩ Ioi (0:ℝ), ENNReal.ofReal (R*x^(-1-k)) := by
  rw [intensity, withDensity_apply _ hs, Measure.restrict_restrict hs]

theorem intensity_no_nonpositive (k R : ℝ) : intensity k R (Iic 0) = 0 := by
  rw [intensity_apply k R _ measurableSet_Iic]
  rw [show Iic (0:ℝ) ∩ Ioi 0 = ∅ by ext x; simp only [mem_inter_iff, mem_Iic,
    mem_Ioi, mem_empty_iff_false, iff_false]; exact fun h => (not_lt_of_ge h.1) h.2]
  simp

/-- Exhausting positive jumps by deterministic lower cutoffs recovers the full
compensation integral; the singular integral is never split into divergent parts. -/
theorem lower_cutoff_compensation {k h R : ℝ} (hk1 : 1 < k) (hk2 : k < 2) (hh : 0 ≤ h) :
    Tendsto (fun n : ℕ => ∫ x in Ioi (1/(n+1):ℝ),
      R*((h*x-Real.log (1+h*x))*x^(-1-k))) atTop
      (𝓝 (R*(-(h^k)*(Real.pi/(k*Real.sin (Real.pi*k)))))) := by
  let f (x : ℝ) := R*((h*x-Real.log (1+h*x))*x^(-1-k))
  have hi : IntegrableOn f (Ioi 0) := ((RarePoissonEntropyMellin.compensated_jump_integral hk1 hk2 hh).1).const_mul R
  have hu : (⋃ n : ℕ, Ioi (1/(n+1):ℝ)) = Ioi 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact (show 0 ≤ (1/(n+1):ℝ) by positivity).trans_lt hn
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < x from hx)
      exact mem_iUnion.mpr ⟨n,hn⟩
  have hmon : Monotone (fun n : ℕ => Ioi (1/(n+1):ℝ)) := by
    intro m n hmn
    apply Ioi_subset_Ioi
    apply one_div_le_one_div_of_le (by positivity)
    have hm : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hmn
    linarith
  have hi' : IntegrableOn f (⋃ n : ℕ, Ioi (1/(n+1):ℝ)) := hu.symm ▸ hi
  have ht := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioi) hmon hi'
  rw [hu] at ht
  have he : (∫ x in Ioi 0, f x) = R*(-(h^k)*(Real.pi/(k*Real.sin (Real.pi*k)))) := by
    unfold f
    rw [integral_const_mul, (RarePoissonEntropyMellin.compensated_jump_integral hk1 hk2 hh).2]
  simpa only [he] using ht

end RarePoissonIntensity
