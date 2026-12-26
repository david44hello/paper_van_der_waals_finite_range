-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GapProof5
public import VanDerWaals.Proofs.GapProof6

/-!
# The gap proposition

The choice of the constants: `ε`, then the bounds for the small quantities, then `τ₀`, then the errors, `δ`, and at last the
side `l` of the blocks, which is `δ / γ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace VdW

variable {d : ℕ}

/-- `(1 + log l) / l` tends to zero. -/
lemma tendsto_log_div : Tendsto (fun l : ℝ => (1 + Real.log l) / l) atTop (𝓝 0) := by
  have h1 : Tendsto (fun l : ℝ => l⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h2 : Tendsto (fun l : ℝ => Real.log l / l) atTop (𝓝 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa using this
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun l => ?_
  rw [add_div, one_div]

/-- All errors that depend on the side of the blocks are small if the blocks are large. -/
lemma exists_large_side {C Cz A K c b₁ b₂ b₃ b₄ : ℝ} (hc : 0 < c) (h1 : 0 < b₁) (h2 : 0 < b₂) (h3 : 0 < b₃) (h4 : 0 < b₄)
    (L₀ : ℝ) : ∃ L : ℝ, 0 < L ∧ ∀ l : ℝ, L ≤ l → L₀ ≤ l ∧ C * ((1 + Real.log l) / l) ≤ b₁ ∧
      Cz * Real.exp (-c * l) ≤ b₂ ∧ Cz / l ≤ b₃ ∧ A / l ≤ b₃ ∧ K / l ≤ b₄ := by
  have t1 : Tendsto (fun l : ℝ => C * ((1 + Real.log l) / l)) atTop (𝓝 0) := by
    simpa using tendsto_log_div.const_mul C
  have t2 : Tendsto (fun l : ℝ => Cz * Real.exp (-c * l)) atTop (𝓝 0) := by
    have h5 : Tendsto (fun l : ℝ => -c * l) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h5).const_mul Cz
  have t3 : ∀ a : ℝ, Tendsto (fun l : ℝ => a / l) atTop (𝓝 0) := fun a => tendsto_const_nhds.div_atTop tendsto_id
  have hev := ((((((eventually_ge_atTop L₀).and (t1.eventually_le_const h1)).and (t2.eventually_le_const h2)).and
    ((t3 Cz).eventually_le_const h3)).and ((t3 A).eventually_le_const h3)).and ((t3 K).eventually_le_const h4))
  obtain ⟨L, hL⟩ := eventually_atTop.1 hev
  refine ⟨max L 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun l hl => ?_⟩
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := hL l ((le_max_left _ _).trans hl)
  exact ⟨a1, a2, a3, a4, a5, a6⟩

/-- `a / (b (x + 1))` bounds the product with `x`. -/
lemma mul_div_succ_le {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 < b) : x * (a / (b * (x + 1))) ≤ a / b := by
  have h1 : x * (a / (b * (x + 1))) = a / b * (x / (x + 1)) := by field_simp
  rw [h1]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))

/-- The block approximation for the force `t J`. -/
lemma approx_smul {J : Pt d → ℝ} {r t γ l ε' : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) {e : Site d → ℝ} (he : ∀ k, 0 ≤ e k)
    {D : ℕ} (hs : ∑ k ∈ near d D, e k ≤ ε')
    (h : ∀ X Y : Conf d, ∀ b k : Site d, |eb (kac J γ) l X Y b (b + k)
      - l ^ d * jj J (l * γ) k * nn l r X b * nn l r Y (b + k)| ≤ l ^ d * e k) :
    (∀ k, 0 ≤ t * e k) ∧ ∑ k ∈ near d D, t * e k ≤ 2 * ε' ∧
    ∀ X Y : Conf d, ∀ b k : Site d, |eb (kac (fun x => t * J x) γ) l X Y b (b + k)
      - l ^ d * jj (fun x => t * J x) (l * γ) k * nn l r X b * nn l r Y (b + k)| ≤ l ^ d * (t * e k) := by
  have h0 : 0 ≤ ∑ k ∈ near d D, e k := Finset.sum_nonneg fun k _ => he k
  refine ⟨fun k => mul_nonneg ht.le (he k), ?_, fun X Y b k => ?_⟩
  · rw [← Finset.mul_sum]
    exact mul_le_mul ht2 hs h0 (by norm_num)
  · rw [eb_kac_smul, jj_smul]
    have e1 : t * eb (kac J γ) l X Y b (b + k) - l ^ d * (t * jj J (l * γ) k) * nn l r X b * nn l r Y (b + k)
        = t * (eb (kac J γ) l X Y b (b + k) - l ^ d * jj J (l * γ) k * nn l r X b * nn l r Y (b + k)) := by ring
    rw [e1, abs_mul, abs_of_pos ht]
    calc _ ≤ t * (l ^ d * e k) := mul_le_mul_of_nonneg_left (h X Y b k) ht.le
      _ = _ := by ring

/-- **The gap proposition.** Ergodic equilibrium states near the kink have a density close to `ρ₁` or to `ρ₂`, uniformly for
the forces `t J` with `t` near `1`. -/
theorem gapAll (d : ℕ) (hS : SplitEntropy d) (hB : BlockEntropy d) (hG : GlueBound d) (hA : BlockApprox d)
    (hP : PressureLower d) (hV : Variational d) (hJ : JJFacts d) (hM : BlockMeans d)
    (hC : CutPartition d) (hE : ErgodicLattice d) (ha : FreeEnergyAdmissible d) : GapAll d := by
  intro hd2 φ J r μs ρ₁ ρ₂ hφ hJl hk ε hε
  have hd : 1 ≤ d := by omega
  have hr1 := hφ.one_le
  have hr : 0 ≤ r := by linarith
  have hN := nmax_pos (d := d)
  have hα := hJl.integral_pos
  -- the kink
  obtain ⟨h0, h12, f1, f2, w1, w2, c, hc, hquad⟩ := kink_facts (admissible_freeEnergy hd ha hφ) hk
  have hρ2 : 0 < ρ₂ := by linarith
  have hW : ∀ ρ, freeEnergy φ ρ < ⊤ → 0 ≤ wR φ (∫ x, J x) μs ρ := fun ρ hρ =>
    (mul_nonneg hc.le (le_min (sq_nonneg _) (sq_nonneg _))).trans (hquad ρ hρ)
  set M := max (|μs| + 1) ρ₂ with hMdef
  have hρ1M : |ρ₁| ≤ M := by rw [abs_of_nonneg h0]; exact h12.le.trans (le_max_right _ _)
  have hρ2M : |ρ₂| ≤ M := by rw [abs_of_pos hρ2]; exact le_max_right _ _
  -- the constants of the three main steps
  obtain ⟨c₃, hc₃, Cz, hCz, δ₁, hδ₁, hδ₁1, hcut⟩ := hC hd2 φ J r μs ρ₁ ρ₂ hφ hJl h0 h12 ⟨c, hc, hquad⟩
  obtain ⟨Co, hCo, hone⟩ := step_one hd hS hB hJ hM hφ hJl M
  obtain ⟨Cw, hCw, hwalls⟩ := walls_bound hd hS hB hG hJ hM hφ hJl M
  -- the bounds for the small quantities
  set θ := ε / 8 / (1 * ((nmax d + ρ₂) + 1)) with hθdef
  have hθ : 0 < θ := by positivity
  have hθ1 : (nmax d + ρ₂) * θ ≤ ε / 8 := by
    have h1 := mul_div_succ_le (x := nmax d + ρ₂) (a := ε / 8) (b := 1) (by positivity) (by positivity) one_pos
    rwa [div_one] at h1
  set A := Cw / θ ^ 3 with hAdef
  have hA0 : 0 ≤ A := by positivity
  set v := min (ε / 8) (c₃ / (32 * (A + 1))) with hvdef
  have hv : 0 < v := lt_min (by positivity) (by positivity)
  have hAv : A * v ≤ c₃ / 32 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hA0).trans (mul_div_succ_le hA0 hc₃.le (by norm_num))
  set q₀ := min (v ^ 2 / (2 * (Cz + 1))) (min (c₃ * (ε / 8) / (1 * ((nmax d + ρ₂) + 1))) (c₃ / 32)) with hq₀def
  have hq₀ : 0 < q₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hq1 : Cz * q₀ ≤ v ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hCz).trans (mul_div_succ_le hCz (by positivity) (by norm_num))
  have hq2 : (nmax d + ρ₂) * q₀ ≤ c₃ * (ε / 8) := by
    have h1 : q₀ ≤ c₃ * (ε / 8) / (1 * ((nmax d + ρ₂) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_div_succ_le (x := nmax d + ρ₂) (a := c₃ * (ε / 8)) (b := 1) (by positivity) (by positivity) one_pos
    rw [div_one] at h2
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2
  have hq3 : q₀ ≤ c₃ / 32 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min 1 (q₀ / (2 * ((ρ₂ + nmax d) + 1))), lt_min one_pos (by positivity), fun τ₀ hτ₀ hτ₁ => ?_⟩
  have hτ1 : τ₀ ≤ 1 := hτ₁.trans (min_le_left _ _)
  have hτ2 : τ₀ * (ρ₂ + nmax d) ≤ q₀ / 2 := by
    have h1 := mul_div_succ_le (x := ρ₂ + nmax d) (a := q₀) (b := 2) (by positivity) hq₀.le (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (hτ₁.trans (min_le_right _ _)) (show 0 ≤ ρ₂ + nmax d by positivity)
    linarith
  -- the errors
  set e₀ := min (q₀ / 2) (τ₀ * (ε / 2)) with he₀def
  have he₀ : 0 < e₀ := lt_min (by positivity) (by positivity)
  set ε' := min (e₀ / 12) (c₃ / (64 * (A + 1))) with hε'def
  have hε' : 0 < ε' := lt_min (by positivity) (by positivity)
  have hε1 : 3 * ε' ≤ e₀ / 4 := by linarith [min_le_left (e₀ / 12) (c₃ / (64 * (A + 1)))]
  have hε2 : A * (2 * ε') ≤ c₃ / 32 := by
    have h1 := (mul_le_mul_of_nonneg_left (min_le_right (e₀ / 12) (c₃ / (64 * (A + 1)))) hA0).trans
      (mul_div_succ_le hA0 hc₃.le (by norm_num))
    linarith
  obtain ⟨s₁, hs₁, γ₁, hγ₁, hp1⟩ := hP hd φ J r hφ hJl ρ₁ M f1 ε' hε'
  obtain ⟨s₂, hs₂, γ₂, hγ₂, hp2⟩ := hP hd φ J r hφ hJl ρ₂ M f2 ε' hε'
  obtain ⟨δ₀, hδ₀, l₀, hl₀, happ⟩ := hA hd J r hJl hr1 ε' hε'
  set δ := min δ₁ δ₀ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₀
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans hδ₁1
  obtain ⟨l₁, hcut⟩ := hcut δ hδ (min_le_left _ _)
  obtain ⟨L, hL, hlarge⟩ := exists_large_side (C := Co + Cw) (Cz := Cz) (A := A) (K := kd d r) (c := c₃ / 32)
    (b₁ := e₀ / 4) (b₂ := v ^ 2 / 2) (b₃ := c₃ / 32) (b₄ := ε / 8) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (max (max 2 r) (max l₀ l₁))
  set Q := (∫ x, J x) * nmax d ^ 2 with hQdef
  have hQ : 0 < Q := by positivity
  set s := min (1 / 2) (min (e₀ / (4 * (Q + 1))) (min s₁ s₂)) with hsdef
  have hs : 0 < s := lt_min (by norm_num) (lt_min (by positivity) (lt_min hs₁ hs₂))
  have hsQ : Q * s ≤ e₀ / 4 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hQ.le).trans
      (mul_div_succ_le hQ.le he₀.le (by norm_num))
  refine ⟨s, hs, min 1 (min (δ / L) (min γ₁ γ₂)), lt_min one_pos (lt_min (by positivity) (lt_min hγ₁ hγ₂)),
    fun γ t hγ hγ₀ hts => ?_⟩
  have hγ1 : γ ≤ 1 := hγ₀.trans (min_le_left _ _)
  have hγL : γ ≤ δ / L := hγ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγγ₁ : γ ≤ γ₁ := hγ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγγ₂ : γ ≤ γ₂ := hγ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hts0 : |t - 1| ≤ 1 / 2 := hts.trans (min_le_left _ _)
  have hts1 : |t - 1| ≤ s₁ := hts.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hts2 : |t - 1| ≤ s₂ := hts.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ht : 0 < t := by linarith [(abs_le.1 hts0).1]
  have ht2 : t ≤ 2 := by linarith [(abs_le.1 hts0).2]
  -- the blocks
  set l := δ / γ with hldef
  have hlγ : l * γ = δ := by rw [hldef]; field_simp
  have hLl : L ≤ l := by
    rw [hldef, le_div_iff₀ hγ]
    rwa [le_div_iff₀ hL, mul_comm] at hγL
  obtain ⟨hl00, g1, g2, g3, g4, g5⟩ := hlarge l hLl
  have hl2 : 2 ≤ l := (le_max_left _ _).trans ((le_max_left _ _).trans hl00)
  have hrl : r ≤ l := (le_max_right _ _).trans ((le_max_left _ _).trans hl00)
  have hl0 : l₀ ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hl00)
  have hl1 : l₁ ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans hl00)
  have hlpos : 0 < l := by linarith
  have hlone : 1 ≤ l := by linarith
  have hld : l ≤ l ^ d := le_self_pow₀ hlone (by omega)
  obtain ⟨D, hD1, hD2⟩ : ∃ D : ℕ, 1 / δ + 1 ≤ D ∧ (D : ℝ) ≤ 1 / δ + 3 := by
    refine ⟨⌈1 / δ⌉₊ + 1, ?_, ?_⟩
    · push_cast; linarith [Nat.le_ceil (1 / δ)]
    · push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 1 / δ by positivity)]
  obtain ⟨e, he, hes, hek⟩ := happ l γ hl0 hγ (by rw [hlγ]; exact min_le_right _ _)
  obtain ⟨he', hes', hek'⟩ := approx_smul ht ht2 he (hes D) hek
  have hj := jData hd hJ hJl hδ hD1
  -- the errors for this side of the blocks
  have hlog : 0 ≤ (1 + Real.log l) / l := by have := Real.log_nonneg hlone; positivity
  have hQt : |t - 1| * (∫ x, J x) * nmax d ^ 2 ≤ e₀ / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hts hQ.le
    rw [hQdef] at h1 hsQ
    linarith
  have hco : Co * ((1 + Real.log l) / l) ≤ e₀ / 4 := (mul_le_mul_of_nonneg_right (by linarith) hlog).trans g1
  have hcw : Cw * ((1 + Real.log l) / l) ≤ e₀ / 4 := (mul_le_mul_of_nonneg_right (by linarith) hlog).trans g1
  have herr : ε' + |t - 1| * (∫ x, J x) * nmax d ^ 2 + 2 * ε' + Co * ((1 + Real.log l) / l) ≤ e₀ := by linarith
  -- the pressure
  have hpv : ∀ ρ, wR φ (∫ x, J x) μs ρ = 0 → pvdW φ (∫ x, J x) μs
      = μs * ρ + (∫ x, J x) / 2 * ρ ^ 2 - (freeEnergy φ ρ).toReal := by
    intro ρ hρ; rw [wR] at hρ; linarith
  have hμM : ∀ μ, |μ - μs| ≤ τ₀ → |μ| ≤ M := by
    intro μ hμ
    have h1 : |μ| ≤ |μ - μs| + |μs| := by simpa using abs_add_le (μ - μs) μs
    exact le_trans (by linarith) (le_max_left _ _)
  have hP1 : ∀ μ, |μ - μs| ≤ τ₀ → pvdW φ (∫ x, J x) μs + (μ - μs) * ρ₁ - ε' ≤ pressure (pot φ (fun x => t * J x) γ) μ := by
    intro μ hμ
    have h1 := hp1 γ t μ hγ hγγ₁ hts1 (hμM μ hμ)
    rw [hpv ρ₁ w1]; linarith
  have hP2 : ∀ μ, |μ - μs| ≤ τ₀ → pvdW φ (∫ x, J x) μs + (μ - μs) * ρ₂ - ε' ≤ pressure (pot φ (fun x => t * J x) γ) μ := by
    intro μ hμ
    have h1 := hp2 γ t μ hγ hγγ₂ hts2 (hμM μ hμ)
    rw [hpv ρ₂ w2]; linarith
  -- the data for an equilibrium state
  have hdata : ∀ μ (ω : Measure (Conf d)), IsEquilibrium (pot φ (fun x => t * J x) γ) μ ω →
      BlkData φ J r t γ l μ δ D (fun k => t * e k) (2 * ε') ω := by
    intro μ ω hω
    obtain ⟨Cφ, hφt⟩ := hφ.tame
    obtain ⟨BJ, hBJ⟩ := (hJl.smul ht).bounded
    obtain ⟨hrel, heq, -⟩ := (hV hd _ _ _ (tame_pot hφt (hJl.smul ht) hBJ hγ hγ1)).2.1 μ ω hω
    obtain ⟨_, _, hbl⟩ := hB hd φ r hφ
    exact ⟨ht, ht2, hγ, hγ1, hl2, hrl, hδ, hδ1, hlγ, hD1, he', hes', hek', hω.toIsState, hrel, heq,
      (hbl ω l Zz 0 1 hω.toIsState hrel hl2 hrl (partition_Zz l)).1⟩
  have hmeans : ∀ μ (ω : Measure (Conf d)), |μ - μs| ≤ τ₀ → IsEquilibrium (pot φ (fun x => t * J x) γ) μ ω →
      ∫ X, wp φ J μs δ l r D X 0 ∂ω ≤ |μ - μs| * (ρ₂ + nmax d) + e₀ ∧
      0 ≤ (μ - μs) * (∫ X, nn l r X 0 ∂ω - ρ₁) + e₀ ∧ 0 ≤ (μ - μs) * (∫ X, nn l r X 0 ∂ω - ρ₂) + e₀ := by
    intro μ ω hμ hω
    have h := hdata μ ω hω
    obtain ⟨a1, a2, a3⟩ := means_small (C := Co) h hr hj hW h0 h12 (hP1 μ hμ) (hP2 μ hμ)
      (hone t γ l μs μ δ D _ _ ω h (hμM μ hμ))
    exact ⟨by linarith, by linarith, by linarith⟩
  have hdens : ∀ μ (ω : Measure (Conf d)), IsEquilibrium (pot φ (fun x => t * J x) γ) μ ω →
      |density ω - ∫ X, nn l r X 0 ∂ω| ≤ ε / 8 := fun μ ω hω =>
    (density_mean hd hM hφ (hdata μ ω hω)).trans g5
  have he₀τ : e₀ ≤ τ₀ * (ε / 2) := min_le_right _ _
  refine ⟨fun μ hμ ω hω herg => ?_, fun ω hω => ?_, fun ω hω => ?_⟩
  · -- the ergodic equilibrium states
    have h := hdata μ ω hω
    obtain ⟨Z, σ, B, hcd⟩ := hcut l hl1 D hD1 hD2 ω hω.toIsState h.hfin
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩ := hcd
    have hcD : CutData φ J r μs ρ₁ ρ₂ c₃ Cz δ l D ω Z σ B := ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩
    have hτρ : |μ - μs| * (ρ₂ + nmax d) ≤ q₀ / 2 := (mul_le_mul_of_nonneg_right hμ (by positivity)).trans hτ2
    have hwq : ∫ X, wp φ J μs δ l r D X 0 ∂ω ≤ q₀ := by
      have h1 := (hmeans μ ω hμ hω).1
      have h2 : e₀ ≤ q₀ / 2 := min_le_left _ _
      linarith
    have hexp : Cz * q₀ + Cz * Real.exp (-(c₃ / 32) * l ^ d) ≤ v ^ 2 := by
      have h1 : Real.exp (-(c₃ / 32) * l ^ d) ≤ Real.exp (-(c₃ / 32) * l) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left hld (show 0 ≤ c₃ / 32 by positivity)
        linarith
      have h2 := (mul_le_mul_of_nonneg_left h1 hCz).trans g2
      linarith
    refine first_claim hd hM hE hφ h hj herg hW h0 h12 hcD hc₃ hCz (θ := θ) hv.le (min_le_left _ _) g5 hwq hexp hq2 hθ1 ?_
    intro hθ₁ hθ₂
    -- the density of the walls is zero
    have hp : pvdW φ (∫ x, J x) μs - pressure (pot φ (fun x => t * J x) γ) μ ≤ |μ - μs| * ρ₂ + ε' := by
      have h1 := hP2 μ hμ
      have h2 : -(|μ - μs| * ρ₂) ≤ (μ - μs) * ρ₂ := by
        have := mul_le_mul_of_nonneg_right (neg_abs_le (μ - μs)) hρ2.le
        linarith
      linarith
    have hb := hwalls t γ l μs μ δ ρ₁ ρ₂ c₃ Cz σ v θ (|μ - μs| * ρ₂ + ε') D _ _ ω Z B h (hμM μ hμ) hρ1M hρ2M hW hcD hp
      (by positivity) hv.le ((add_le_add_left (mul_le_mul_of_nonneg_left hwq hCz) _).trans hexp) hθ hθ₁ hθ₂
    have hCzl : Cz / l ^ d ≤ c₃ / 32 := (div_le_div_of_nonneg_left hCz hlpos hld).trans g3
    have hAs : Cw * (v + 2 * ε' + 1 / l) / θ ^ 3 = A * v + A * (2 * ε') + A / l := by rw [hAdef]; ring
    have hT : 0 ≤ |t - 1| * (∫ x, J x) * nmax d ^ 2 := by positivity
    have hsmall : c₃ / 16 + (|μ - μs| * ρ₂ + ε' + |μ - μs| * nmax d + |t - 1| * (∫ x, J x) * nmax d ^ 2 / 2
        + |t - 1| * (∫ x, J x) * nmax d ^ 2 / 4 + (2 * ε' + Cw * ((1 + Real.log l) / l)) + Cz / l ^ d
        + Cw * (v + 2 * ε' + 1 / l) / θ ^ 3) ≤ c₃ / 2 := by
      rw [hAs]
      have h2 : e₀ ≤ q₀ / 2 := min_le_left _ _
      linarith
    have hf := hb.trans (mul_le_mul_of_nonneg_right hsmall hcD.σ0)
    have hσ : σ * c₃ ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_left hσ hc₃) hcD.σ0
  · -- the left end
    have h1 := (hmeans (μs - τ₀) ω (by simp [abs_of_pos hτ₀]) hω).2.1
    have h2 := (abs_le.1 (hdens _ ω hω)).2
    have h3 : τ₀ * (∫ X, nn l r X 0 ∂ω - ρ₁) ≤ τ₀ * (ε / 2) := by linarith
    have h4 := le_of_mul_le_mul_left h3 hτ₀
    linarith
  · -- the right end
    have h1 := (hmeans (μs + τ₀) ω (by simp [abs_of_pos hτ₀]) hω).2.2
    have h2 := (abs_le.1 (hdens _ ω hω)).1
    have h3 : τ₀ * (ρ₂ - ∫ X, nn l r X 0 ∂ω) ≤ τ₀ * (ε / 2) := by linarith
    have h4 := le_of_mul_le_mul_left h3 hτ₀
    linarith

end VdW
