module

public import RareCutoffLevyMeasure

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace RareCutoffCompound
noncomputable section

def shell (κ R lo hi : ℝ) : Measure ℝ :=
  (RarePoissonIntensity.intensity κ R).restrict (Ioc lo hi)

theorem shell_finite {κ R lo hi : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) (hlo : 0 < lo) :
    IsFiniteMeasure (shell κ R lo hi) := by
  have := levyCut_finite hκ hR hlo
  exact isFiniteMeasure_of_le (levyCut κ R lo) (Measure.restrict_mono_set _ fun _ x => x.1)

theorem shell_nonzero {κ R lo hi : ℝ} (hκ : 0 < κ) (hR : 0 < R) (hlo : 0 < lo)
    (hhi : lo < hi) : shell κ R lo hi univ ≠ 0 := by
  let ν := RarePoissonIntensity.intensity κ R
  have h := levyCut_mass hκ hR.le hlo
  have h' := levyCut_mass hκ hR.le (hlo.trans hhi)
  simp only [levyCut,Measure.restrict_apply MeasurableSet.univ,univ_inter] at h h'
  change ν (Ioi lo) = _ at h
  change ν (Ioi hi) = _ at h'
  have hu : Ioc lo hi ∪ Ioi hi = Ioi lo := by
    ext x
    constructor
    · rintro (hx|hx)
      · exact (show x ∈ Ioc lo hi from hx).1
      · exact hhi.trans hx
    · intro hx
      rcases le_or_gt x hi with hk|hk
      · exact Or.inl ⟨hx,hk⟩
      · exact Or.inr hk
  have hd : Disjoint (Ioc lo hi) (Ioi hi) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have hd' := measure_union (μ := ν) hd measurableSet_Ioi
  rw [hu,h,h'] at hd'
  have hp : ENNReal.ofReal (R*hi^(-κ)/κ) < ENNReal.ofReal (R*lo^(-κ)/κ) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hlo hhi (neg_neg_of_pos hκ)) hR) hκ
  change ν.restrict (Ioc lo hi) univ ≠ 0
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  intro hzero
  rw [hzero,zero_add] at hd'
  exact hp.ne hd'.symm

theorem cutoff_split {κ R lo hi : ℝ} (hlohi : lo ≤ hi) :
    levyCut κ R lo = shell κ R lo hi + levyCut κ R hi := by
  have he : Ioc lo hi ∪ Ioi hi = Ioi lo := by
    ext x
    constructor
    · rintro (hx|hx)
      · exact (show x ∈ Ioc lo hi from hx).1
      · exact hlohi.trans_lt hx
    · intro hx
      rcases le_or_gt x hi with hk|hk
      · exact Or.inl ⟨hx,hk⟩
      · exact Or.inr hk
  have hd : Disjoint (Ioc lo hi) (Ioi hi) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  unfold levyCut shell
  rw [← he, Measure.restrict_union hd measurableSet_Ioi]

end
end RareCutoffCompound
