module

public import RareCanonicalDensity
public import RareGaussianProductGrid

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BigOperators ProbabilityTheory
namespace RarePhysicalFamilyApprox
open RareBlockBudgets RareVisibleCompactBridge RareCompactExperiment RareSequenceComparison
open RareFiniteCharacteristicGrid RareGaussianProductGrid

noncomputable section
def canonicalScore {Y : Type*} (r : Y → ℝ) (q a : ℝ) (w : ℕ → Y) : ℝ :=
  a * RareRawStationaryBlock.block ((1-q)/q) 0 (RareInteriorSchedule.interior q a)
    (fun j => q*r (w j))

-- Finite-dependent law products and cutoff bootstrap.
set_option maxHeartbeats 900000 in
theorem canonical_compact_scaled {Y Ξ : Type*} [MeasurableSpace Y] [MeasurableSpace Ξ]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ)
    (mr : Measurable r) (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y,r y ∂μ)=1)
    (y₀ : Y) (n : ℝ → ℕ) {q H : ℝ} (hq : 0<q) (hq1 : q<1) (hH : 0<H)
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (g : ℝ → Ξ → ℝ)
    (mg : ∀ h ∈ Icc 0 H, Measurable (g h))
    (ig : ∀ h ∈ Icc 0 H, Integrable (fun w => Real.exp (g h w)) ν)
    (g1 : ∀ h ∈ Icc 0 H, (∫ w, Real.exp (g h w) ∂ν)=1)
    (hchar : ∀ (k : ℕ) (h : Fin k → ℝ), (∀ j, h j ∈ Icc 0 H) → ∀ t : Grid k,
      Tendsto (fun a : ℝ =>
        (∫ w, RareBlockCharacteristic.osc t.ofLp h (canonicalScore r q a w)
          ∂Measure.infinitePi (fun _ : ℕ => μ))^(n a/block a)) (𝓝[>] (0:ℝ))
        (𝓝 (charFun (ν.map (logGrid (fun j => g (h j)))) t))) :
    ∀ δ > 0, ∀ᶠ a in 𝓝[>] (0:ℝ),
      compare (canonicalBlocks μ r q a n)
        (fun h => RareGridComparison.reweight ν (fun w => Real.exp (g h w))) (Icc 0 H) δ := by
  classical
  intro ε hε
  apply RareSequenceComparison.eventually_of_seq
  intro a ha
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let N (m : ℕ) := n (a m)/block (a m)
  let ok (m : ℕ) := 0≤a m ∧ (block (a m):ℝ)*(H*a m)≤1/2 ∧
    0 < strip (2/(-Real.log q)) (a m)
  have hok : ∀ᶠ m in atTop, ok m := by
    have ht : Tendsto (fun x : ℝ => (block x:ℝ)*(H*x)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using ((RareBlockBudgets.terminal.const_mul H).congr
        (fun x => show H*(x*(block x:ℝ))=(block x:ℝ)*(H*x) by ring))
    have hh := ht.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
    filter_upwards [ha.eventually hh,ha.eventually self_mem_nhdsWithin,
      ha.eventually (log_tends.eventually (eventually_ge_atTop 1))] with m hm hp hl
    refine ⟨hp.le,hm.le,?_⟩
    exact Nat.ceil_pos.mpr (mul_pos (div_pos (by norm_num)
      (by linarith [Real.log_neg hq hq1])) (zero_lt_one.trans_le hl))
  let z (m : ℕ) (w : ℕ → Y) := if ok m then
    retainedIncrement r (H*a m) q (RareInteriorSchedule.interior q (a m)) w else 0
  have hgH (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1) : H*h ∈ Icc 0 H :=
    ⟨mul_nonneg hH.le hh.1, by nlinarith [mul_nonneg hH.le (sub_nonneg.mpr hh.2)]⟩
  have hz (m) (hm : ok m) :
      (∀ w, -(1/2:ℝ) ≤ z m w) ∧ Integrable (z m) P ∧ (∫ w, z m w ∂P)=0 := by
    let d := strip (2/(-Real.log q)) (a m)-1
    have hd : d+1=strip (2/(-Real.log q)) (a m) := by dsimp [d]; have := hm.2.2; omega
    have F := stationaryVisibleFactor μ r mr hr ir h1 (mul_nonneg hH.le hm.1) hq hq1
      (block (a m)) d hm.2.1 y₀
    dsimp only at F
    simpa only [z,ite_eq_left hm,hd,RareInteriorSchedule.interior] using F
  have mz (m : ℕ) : Measurable (z m) := by
    by_cases hm : ok m
    · simpa only [z,ite_eq_left hm] using retainedIncrement_measurable r mr (H*a m) q
        (RareInteriorSchedule.interior q (a m))
    · simpa only [z,ite_eq_right hm] using (measurable_const (a := (0:ℝ)) :
        Measurable (fun _ : ℕ → Y => (0:ℝ)))
  have iz (m) : Integrable (z m) P := by
    by_cases hm : ok m
    · exact (hz m hm).2.1
    · simpa only [z,ite_eq_right hm] using (integrable_const (μ := P) (0:ℝ))
  have bz (m) (w) : -(1/2:ℝ) ≤ z m w := by
    by_cases hm : ok m
    · exact (hz m hm).1 w
    · simp [z,hm]
  have cz (m) : (∫ w,z m w ∂P)=0 := by
    by_cases hm : ok m
    · exact (hz m hm).2.2
    · simp [z,hm]
  have zae (m) (hm : ok m) : z m =ᵐ[P] fun w => H*canonicalScore r q (a m) w := by
    have E := retainedIncrement_ae_block μ r mr hr ir h1 hq hq1 (H*a m)
      (RareInteriorSchedule.interior q (a m))
    simpa only [z,ite_eq_left hm,canonicalScore,mul_assoc] using E
  have af (m) (hm : ok m) (h : ℝ) (w : ℕ → Y) :
      RareAncillaryPadding.stationaryAffine r ((H*h)*a m) q
        (Finset.range (RareInteriorSchedule.interior q (a m))) w = 1+h*z m w := by
    rw [show (H*h)*a m=h*(H*a m) by ring]
    simpa only [z,ite_eq_left hm] using retained_affine_eq r (H*a m) h q
      (RareInteriorSchedule.interior q (a m)) w
  have hcg (k : ℕ) (h : Fin k → ℝ) (hh : ∀ i, h i ∈ Icc (0:ℝ) 1) (t : Grid k) :
      Tendsto (fun m => charFun ((null N (fun _ => P) m).map
        (logGrid (fun j w => Real.log (density N z m (h j) w)))) t) atTop
        (𝓝 (charFun (ν.map (logGrid (fun j => g (H*h j)))) t)) := by
    apply ((hchar k (fun j => H*h j) (fun j => hgH _ (hh j)) t).comp ha).congr'
    filter_upwards [hok] with m hm
    have e : logGrid (fun j w => Real.log (density N z m (h j) w)) =
        gridLogs (N := N m) h (z m) := by
      funext w
      unfold logGrid gridLogs
      congr 1
      funext j
      change Real.log (∏ i : Fin (N m), (1+h j*z m (w i))) = _
      exact Real.log_prod (fun i _ => ne_of_gt (by
        have h := mul_le_mul_of_nonneg_left (bz m (w i)) (hh j).1
        nlinarith [(hh j).2] : 0 < 1+h j*z m (w i)))
    rw [e, null, charFun_grid P h (z m) (mz m) t]
    apply congrArg (fun x : ℂ => x ^ (N m))
    apply integral_congr_ae
    filter_upwards [zae m hm] with w hw
    have heq : RareBlockCharacteristic.phase t.ofLp (fun j => H*h j) (canonicalScore r q (a m) w) =
        RareBlockCharacteristic.phase t.ofLp h (z m w) := by
      unfold RareBlockCharacteristic.phase
      apply Finset.sum_congr rfl
      intro j _
      rw [hw,show h j*(H*canonicalScore r q (a m) w) = (H*h j)*canonicalScore r q (a m) w by ring]
    simp only [RareBlockCharacteristic.osc,heq]
  have C := visible_product_compact N (fun _ => P) ν z (fun h => g (H*h))
    (fun h hh => mg _ (hgH h hh)) (fun h hh => ig _ (hgH h hh))
    (fun h hh => g1 _ (hgH h hh)) mz iz bz cz hcg ε hε
  filter_upwards [hok,C] with m hm he
  obtain ⟨K,L,hK,hL,hh⟩ := he
  refine ⟨K,L,hK,hL,?_⟩
  intro h hmem
  have hy : h/H ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hmem.1 hH.le,(div_le_one hH).2 hmem.2⟩
  have hh' := hh (h/H) hy
  have hhH : H*(h/H)=h := by field_simp
  rw [hhH] at hh'
  have hsrc : RareGridComparison.reweight (null N (fun _ => P) m) (density N z m (h/H)) =
      canonicalBlocks μ r q (a m) n h := by
    unfold canonicalBlocks RareGridComparison.reweight
    change _ = Measure.pi (fun _ : Fin (N m) => P.withDensity (fun w => ENNReal.ofReal
      (RareAncillaryPadding.stationaryAffine r (h*a m) q
        (Finset.range (RareInteriorSchedule.interior q (a m))) w)))
    have haf (w : ℕ → Y) := af m hm (h/H) w
    rw [hhH] at haf
    simp_rw [haf]
    have hmean : (∫ w, 1+(h/H)*z m w ∂P)=1 := by
      rw [integral_add (integrable_const 1) ((iz m).const_mul (h/H)),integral_const_mul,cz m]
      simp
    exact (RareRawProductStrip.pi_withDensity_joint (fun _ : Fin (N m) => P)
      (fun _ w => 1+(h/H)*z m w)
      (fun _ => (integrable_const 1).add ((iz m).const_mul (h/H)))
      (fun _ w => RareVisibleModulus.affine_nonneg hy.1 hy.2 (bz m w))
      (fun _ => hmean)).symm

  rw [hsrc] at hh'
  exact ⟨fun S hS => by rw [abs_sub_comm]; exact hh'.1 S hS,
    fun S hS => by rw [abs_sub_comm]; exact hh'.2 S hS⟩

end
end RarePhysicalFamilyApprox
