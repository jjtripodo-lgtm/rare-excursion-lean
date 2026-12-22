module

public import RarePhysicalGroupHellinger
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal
namespace RareGroupLikelihood
open RareGroupEnvelope RareActualCappedVisit RareGroupAccepted RareRawPathLaw
variable {Y : Type*} [MeasurableSpace Y]

theorem visit_mean_one (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ)
    (ir : Integrable r μ) (h1 : (∫ x, r x ∂μ)=1)
    (n i l : ℕ) (hfit : i+l≤n) (y₀ : Y) :
    let M := Measure.pi (fun _ : Fin n => μ)
    let z (y : Fin n → Y) := visit r i l (extendWord y₀ n y)
    Integrable z M ∧ (∫ y, z y ∂M)=1 := by
  classical
  dsimp only
  let M := Measure.pi (fun _ : Fin n => μ)
  let len := fun _ : ℕ => l
  let f (j : Fin n) (y : Y) := _root_.cond (scheduleFlags len n {i} j) (r y) 1
  have h (y : Fin n → Y) :
      visit r i l (extendWord y₀ n y) = ∏ j : Fin n, f j (y j) := by
    have hh := mask_product r n {i} len (extendWord y₀ n y)
      (fun j hj => by simpa only [Finset.mem_singleton.mp hj] using hfit)
      (by simp [openAt])
    rw [({i} : Finset ℕ).prod_coe_sort (fun j => visit r j (len j) (extendWord y₀ n y))] at hh
    simpa [f,len,extendWord,Fin.isLt] using hh.symm
  have iF (j : Fin n) : Integrable (f j) μ := by
    unfold f
    cases scheduleFlags len n {i} j <;> simp only [Bool.cond_true, Bool.cond_false]
    · exact integrable_const _
    · exact ir
  have hF (j : Fin n) : (∫ y, f j y ∂μ)=1 := by
    unfold f
    cases scheduleFlags len n {i} j <;> simp [h1]
  simp_rw [h]
  exact ⟨Integrable.fintype_prod iF, by rw [integral_fintype_prod_eq_prod]; simp_rw [hF]; simp⟩

theorem physical_group_linear_density_normalized
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (ir : Integrable r μ)
    (hr : ∀ y, 0≤r y) (h1 : (∫ x, r x ∂μ)=1)
    {a q : ℝ} (ha : 0≤a) (hq : 0≤q) (hq1 : q≤1)
    (n d : ℕ) (G : Finset ℕ) (hfit : ∀ i∈G, i+(d+1)≤n) (y₀ : Y)
    (haG : (G.card:ℝ)*a≤1/2) :
    let M := Measure.pi (fun _ : Fin n => μ)
    let p := canonicalWeight q d
    let len := fun l : Fin (d+1) => (l:ℕ)+1
    let v (y : Fin n → Y) := 1+∑ i ∈ G, a*(single p len r i (extendWord y₀ n y)-1)
    (∀ y, 1/2≤v y) ∧ Integrable v M ∧ (∫ y, v y ∂M)=1 := by
  classical
  dsimp only
  let M := Measure.pi (fun _ : Fin n => μ)
  let p := canonicalWeight q d
  let len := fun l : Fin (d+1) => (l:ℕ)+1
  let T (i : ℕ) (y : Fin n → Y) := single p len r i (extendWord y₀ n y)
  have hT (i : ℕ) (hi : i∈G) : Integrable (T i) M ∧ (∫ y, T i y ∂M)=1 := by
    have hZ (l : Fin (d+1)) := visit_mean_one μ r ir h1 n i (len l)
      ((Nat.add_le_add_left l.isLt i).trans (hfit i hi)) y₀
    change Integrable (fun y => ∑ l, p l*visit r i (len l) (extendWord y₀ n y)) M ∧
      (∫ y, ∑ l, p l*visit r i (len l) (extendWord y₀ n y) ∂M)=1
    have hP (l : Fin (d+1)) :=
      (hZ l).1.const_mul (p l)
    refine ⟨integrable_finsetSum _ (fun l _ => hP l),?_⟩
    rw [integral_finsetSum _ (fun l _ => hP l)]
    refine (Finset.sum_congr rfl (fun l _ => ?_)).trans (canonicalWeight_sum q d)
    rw [integral_const_mul]
    exact (congrArg (fun x : ℝ => p l * x) (hZ l).2).trans (mul_one _)
  have hp : ∀ l, 0≤p l := canonicalWeight_nonneg hq hq1 d
  have hL (y : Fin n → Y) :
      -(G.card:ℝ)*a ≤ ∑ i ∈ G, a*(T i y-1) := by
    calc
      _ = ∑ _i ∈ G, -a := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        have := mul_nonneg ha (single_nonneg p hp len r hr i (extendWord y₀ n y))
        change 0 ≤ a*T i y at this
        linarith
  have hD (i : ℕ) (hi : i∈G) : Integrable (fun y => a*(T i y-1)) M :=
    ((hT i hi).1.sub (integrable_const 1)).const_mul a
  have iD := integrable_finsetSum G hD
  change (∀ y, 1/2≤1+∑ i ∈ G, a*(T i y-1)) ∧
    Integrable (fun y => 1+∑ i ∈ G, a*(T i y-1)) M ∧
    (∫ y, 1+∑ i ∈ G, a*(T i y-1) ∂M)=1
  refine ⟨fun y => by linarith [hL y], (integrable_const 1).add iD, ?_⟩
  rw [integral_add (integrable_const 1) iD,integral_finsetSum _ hD]
  have ez (i : ℕ) (hi : i∈G) : (∫ y, a*(T i y-1) ∂M)=0 := by
    rw [integral_const_mul,integral_sub (hT i hi).1 (integrable_const 1),(hT i hi).2]
    simp
  rw [Finset.sum_eq_zero ez]
  simp
end RareGroupLikelihood
