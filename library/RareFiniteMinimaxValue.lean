module

public import RareFiniteMinimax
public import RareRandomizedRiskTransfer
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory Topology
namespace RareFiniteMinimaxValue
open RareRandomizedRiskTransfer

theorem value_eq_of_attainment {X Θ : Type*} [MeasurableSpace X]
    (Q : Measure X) (P : Θ → Measure X)
    [IsProbabilityMeasure Q] [∀ t, IsProbabilityMeasure (P t)]
    (t₀ : Θ) (R : ℝ)
    (lower : ∀ f, Test f → R ≤ risk Q (P t₀) f)
    (f₀ : X → ℝ) (hf₀ : Test f₀) (upper : ∀ t, risk Q (P t) f₀ ≤ R) :
    value Q P = R := by
  let : Nonempty Θ := ⟨t₀⟩
  apply le_antisymm
  · exact (csInf_le (value_set_bddBelow Q P)
      (show worst Q P f₀ ∈ _ from ⟨_,hf₀,rfl⟩)).trans
      (csSup_le (Set.range_nonempty _) (fun _ ⟨t,ht⟩ => ht ▸ upper t))
  · apply le_csInf (value_set_nonempty Q P)
    rintro _ ⟨f,hf,rfl⟩
    exact (lower f hf).trans (le_csSup (worst_range_bddAbove Q P hf) ⟨t₀,rfl⟩)

theorem affine_product_value {Θ : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun z : ℝ => z) μ) (hz : (∫ z, z ∂μ) = 0)
    (n : ℕ) (b : Θ → ℝ) (t₀ : Θ) (hb0 : 0 ≤ b t₀) (hbmin : ∀ t, b t₀ ≤ b t)
    (hb : ∀ t, ∀ᵐ z ∂μ, 0 ≤ 1+b t*z) :
    value (Measure.pi (fun _ : Fin n => μ))
        (fun t => Measure.pi (fun _ : Fin n => RareFiniteMinimax.tilt μ (b t))) =
      ∫ x, min 1 (RareFiniteMinimax.likelihood (b t₀) x) ∂Measure.pi (fun _ : Fin n => μ) := by
  let : ∀ t, IsProbabilityMeasure (RareFiniteMinimax.tilt μ (b t)) :=
    fun t => RareFiniteMinimax.tilt_probability μ hi hz (b t) (hb t)
  let : ∀ t, IsProbabilityMeasure (Measure.pi (fun _ : Fin n => RareFiniteMinimax.tilt μ (b t))) :=
    fun _ => inferInstance
  have h := RareFiniteMinimax.exact_finite_minimax μ hi hz n hb0 (hb t₀)
  exact value_eq_of_attainment _ _ t₀ _
    (fun f hf => h.1 f hf.1 hf.2) _ ⟨h.2.1,h.2.2.1⟩
    (fun t => h.2.2.2.2 (b t) (hbmin t) (hb t))

theorem value_limit_of_kernels {X Y : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSpace (Y n)] {Θ : Type*} [Nonempty Θ]
    (Q : ∀ n, Measure (X n)) (P : ∀ n, Θ → Measure (X n))
    (Q' : ∀ n, Measure (Y n)) (P' : ∀ n, Θ → Measure (Y n))
    [∀ n, IsProbabilityMeasure (Q n)] [∀ n t, IsProbabilityMeasure (P n t)]
    [∀ n, IsProbabilityMeasure (Q' n)] [∀ n t, IsProbabilityMeasure (P' n t)]
    (K : ∀ n, Kernel (X n) (Y n)) (J : ∀ n, Kernel (Y n) (X n))
    [∀ n, IsMarkovKernel (K n)] [∀ n, IsMarkovKernel (J n)]
    (ε δ : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0)) (hd : Tendsto δ atTop (𝓝 0))
    (hQ : ∀ n s, MeasurableSet s → |(K n ∘ₘ Q n).real s - (Q' n).real s| ≤ ε n)
    (hP : ∀ n t s, MeasurableSet s → |(K n ∘ₘ P n t).real s - (P' n t).real s| ≤ δ n)
    (hQ' : ∀ n s, MeasurableSet s → |(J n ∘ₘ Q' n).real s - (Q n).real s| ≤ ε n)
    (hP' : ∀ n t s, MeasurableSet s → |(J n ∘ₘ P' n t).real s - (P n t).real s| ≤ δ n)
    {R : ℝ} (hr : Tendsto (fun n => value (Q' n) (P' n)) atTop (𝓝 R)) :
    Tendsto (fun n => value (Q n) (P n)) atTop (𝓝 R) := by
  have hB (n : ℕ) := abs_le.mp (value_abs_le_of_kernels (K n) (J n)
    (Q n) (P n) (Q' n) (P' n) (hQ n) (hP n) (hQ' n) (hP' n))
  have hsum := he.add hd
  have hmin := hr.sub hsum
  have hmax := hr.add hsum
  simp only [add_zero,sub_zero] at hmin hmax
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hmax
    (fun n => by linarith [(hB n).1]) (fun n => by linarith [(hB n).2])

end RareFiniteMinimaxValue
