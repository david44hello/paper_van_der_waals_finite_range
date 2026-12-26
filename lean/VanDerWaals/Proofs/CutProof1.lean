-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Core
public import VanDerWaals.Proofs.Field
public import VanDerWaals.Proofs.GridProof

/-!
# Labels, visible walls and the cut partition of one configuration

Everything in this file is about one fixed configuration of good and bad blocks. `g 1 b` and `g 2 b` say that the block `b` is
good of the type `1` or `2`.
-/

@[expose] public section

open Set

namespace VdW

variable {d : ℕ}

lemma mem_near {D : ℕ} {k : Site d} : k ∈ near d D ↔ ∀ i, |k i| ≤ D := by
  simp [near, Fintype.mem_piFinset, abs_le]

/-- Two blocks at distance at most `n` are connected by a path with `n` steps that stays in the smallest box with the two blocks. -/
lemma exists_path (x y : Site d) (n : ℕ) (h : ∀ i, |x i - y i| ≤ n) :
    ∃ p : ℕ → Site d, p 0 = x ∧ p n = y ∧ (∀ s t i, |p s i - p t i| ≤ |(s : ℤ) - t|) ∧
      (∀ s i, min (x i) (y i) ≤ p s i ∧ p s i ≤ max (x i) (y i)) ∧
      ∀ s, p s = p (s + 1) ∨ Nb (p s) (p (s + 1)) := by
  have hL : ∀ (s t : ℕ) (i : Fin d), |(x i + max (-(s : ℤ)) (min s (y i - x i))) -
      (x i + max (-(t : ℤ)) (min t (y i - x i)))| ≤ |(s : ℤ) - t| := by
    intro s t i
    rw [abs_le]
    rcases abs_cases ((s : ℤ) - t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> constructor <;> omega
  refine ⟨fun s i => x i + max (-(s : ℤ)) (min s (y i - x i)), ?_, ?_, hL, ?_, ?_⟩
  · funext i
    push_cast
    omega
  · funext i
    have := abs_le.1 (h i)
    dsimp only
    omega
  · intro s i
    dsimp only
    omega
  · intro s
    by_cases he : (fun i => x i + max (-(s : ℤ)) (min s (y i - x i))) =
        fun i => x i + max (-((s + 1 : ℕ) : ℤ)) (min ((s + 1 : ℕ) : ℤ) (y i - x i))
    · exact Or.inl he
    · refine Or.inr ⟨he, fun i => (hL s (s + 1) i).trans ?_⟩
      push_cast
      rw [abs_le]
      omega

open Classical in
/-- The label of a block: `i` if all blocks at distance at most `R` are good of the type `i`, and `0` otherwise. -/
noncomputable def lab (R : ℕ) (g : ℕ → Site d → Prop) (b : Site d) : ℕ :=
  if ∀ k ∈ near d R, g 1 (b + k) then 1 else if ∀ k ∈ near d R, g 2 (b + k) then 2 else 0

lemma lab_cases (R : ℕ) (g : ℕ → Site d → Prop) (b : Site d) :
    lab R g b = 0 ∨ lab R g b = 1 ∨ lab R g b = 2 := by
  unfold lab
  split_ifs <;> simp

/-- All blocks near a block with the label `i ≠ 0` are good of the type `i`. -/
lemma lab_spec {R : ℕ} {g : ℕ → Site d → Prop} {b c : Site d} (h : lab R g b ≠ 0)
    (hc : ∀ i, |c i - b i| ≤ R) : g (lab R g b) c := by
  have hk : c - b ∈ near d R := mem_near.2 fun i => by simpa using hc i
  unfold lab at h ⊢
  split_ifs at h ⊢ with h1 h2
  · simpa using h1 _ hk
  · simpa using h2 _ hk
  · exact absurd rfl h

/-- Neighbors with labels `≠ 0` have the same label. -/
lemma lab_nb {R : ℕ} (hR : 1 ≤ R) {g : ℕ → Site d → Prop} (hex : ∀ b, ¬ (g 1 b ∧ g 2 b)) {b b' : Site d}
    (hb : Nb b b') (h : lab R g b ≠ 0) (h' : lab R g b' ≠ 0) : lab R g b = lab R g b' := by
  have h1 := lab_spec h (c := b) (fun i => by simp)
  have h2 := lab_spec h' (c := b) (fun i => (hb.2 i).trans (by exact_mod_cast hR))
  rcases lab_cases R g b with e | e | e <;> rcases lab_cases R g b' with e' | e' | e' <;>
    rw [e] at h h1 ⊢ <;> rw [e'] at h' h2 ⊢ <;> first | exact absurd rfl h | exact absurd rfl h' | skip
  · exact (hex b ⟨h1, h2⟩).elim
  · exact (hex b ⟨h2, h1⟩).elim

/-- Near a block with the label `0` there is a bad block. -/
lemma exists_bad {R : ℕ} {g : ℕ → Site d → Prop} (hnb : ∀ b b', Nb b b' → ¬ (g 1 b ∧ g 2 b')) {b : Site d}
    (hb : lab R g b = 0) : ∃ c, (∀ i, |c i - b i| ≤ R) ∧ ¬ g 1 c ∧ ¬ g 2 c := by
  by_contra hcon
  push Not at hcon
  have key : ∀ i j, (i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) → g i b → ∀ k ∈ near d R, g i (b + k) := by
    intro i j hij hgb k hk
    have hk' := mem_near.1 hk
    obtain ⟨p, hp0, hpn, -, hpc, hpN⟩ := exists_path b (b + k) R (by simpa using hk')
    have : ∀ s, g i (p s) := by
      intro s
      induction s with
      | zero => rwa [hp0]
      | succ s ih =>
        rcases hpN s with h | h
        · rwa [← h]
        · have hc : ∀ i, |p (s + 1) i - b i| ≤ R := by
            intro i
            have h1 := hpc (s + 1) i
            have h2 := abs_le.1 (hk' i)
            rw [Pi.add_apply] at h1
            rw [abs_le]
            omega
          rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_contra h1
            exact hnb _ _ h ⟨ih, hcon _ hc h1⟩
          · by_contra h2
            have h1 : g 1 (p (s + 1)) := by_contra fun h1 => h2 (hcon _ hc h1)
            exact hnb _ _ h.symm ⟨h1, ih⟩
    rw [← hpn]
    exact this R
  unfold lab at hb
  split_ifs at hb with h1 h2
  by_cases h : g 1 b
  · exact h1 (key 1 2 (by simp) h)
  · exact h2 (key 2 1 (by simp) (hcon b (fun i => by simp) h))

/-- The facts on the visible walls `Γ` and the types `τ` of one configuration. -/
structure Walls (R : ℕ) (g : ℕ → Site d → Prop) (Γ : Set (Site d)) (τ : Site d → ℕ) : Prop where
  excl : ∀ b, ¬ (g 1 b ∧ g 2 b)
  exclNb : ∀ b b', Nb b b' → ¬ (g 1 b ∧ g 2 b')
  zero : ∀ b, b ∈ Γ → lab R g b = 0
  grow : ∀ b b', b ∈ Γ → Nb b b' → lab R g b' = 0 → b' ∈ Γ
  types : ∀ b, b ∉ Γ → τ b = 1 ∨ τ b = 2
  const : ∀ b b', b ∉ Γ → b' ∉ Γ → Nb b b' → τ b = τ b'
  bdry : ∀ b b', b ∈ Γ → b' ∉ Γ → Nb b b' → lab R g b' ≠ 0 ∧ τ b' = lab R g b'

namespace Walls

variable {R : ℕ} {g : ℕ → Site d → Prop} {Γ : Set (Site d)} {τ : Site d → ℕ}

/-- Near each block of `Γ` there is a bad block such that the whole cube with radius `R` around it lies in `Γ`. -/
lemma exists_cube (h : Walls R g Γ τ) {b : Site d} (hb : b ∈ Γ) :
    ∃ c, (∀ i, |c i - b i| ≤ R) ∧ ¬ g 1 c ∧ ¬ g 2 c ∧ ∀ y, (∀ i, |y i - c i| ≤ R) → y ∈ Γ := by
  obtain ⟨c, hc, h1, h2⟩ := exists_bad h.exclNb (h.zero b hb)
  refine ⟨c, hc, h1, h2, fun y hy => ?_⟩
  have hz : ∀ x, (∀ i, |x i - c i| ≤ R) → lab R g x = 0 := by
    intro x hx
    by_contra hne
    have h3 := lab_spec hne (c := c) (fun i => by rw [abs_sub_comm]; exact hx i)
    rcases lab_cases R g x with e | e | e
    · exact hne e
    · rw [e] at h3; exact h1 h3
    · rw [e] at h3; exact h2 h3
  obtain ⟨p, hp0, hpn, -, hpc, hpN⟩ := exists_path b y (2 * R) (fun i => by
    have h3 := abs_le.1 (hc i)
    have h4 := abs_le.1 (hy i)
    rw [abs_le]; push_cast; omega)
  have : ∀ s, p s ∈ Γ := by
    intro s
    induction s with
    | zero => rwa [hp0]
    | succ s ih =>
      rcases hpN s with h' | h'
      · rwa [← h']
      · refine h.grow _ _ ih h' (hz _ fun i => ?_)
        have h3 := abs_le.1 (hc i)
        have h4 := abs_le.1 (hy i)
        have h5 := hpc (s + 1) i
        rw [abs_le]; omega
  rw [← hpn]
  exact this _

/-- Two blocks outside of `Γ` at distance at most `2 R` have the same type. -/
lemma type_eq (h : Walls R g Γ τ) {b b' : Site d} (hb : b ∉ Γ) (hb' : b' ∉ Γ)
    (hd : ∀ i, |b i - b' i| ≤ 2 * R) : τ b = τ b' := by
  obtain ⟨p, hp0, hpn, hpL, -, hpN⟩ := exists_path b b' (2 * R) (fun i => by push_cast; exact hd i)
  have key : ∀ t, t ≤ 2 * R → p t ∉ Γ → τ (p t) = τ b := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht hpt
      rcases Nat.eq_zero_or_pos t with rfl | h0
      · rw [hp0]
      obtain ⟨s, hs, hsΓ, hmax⟩ : ∃ s < t, p s ∉ Γ ∧ ∀ q, s < q → q < t → p q ∈ Γ := by
        classical
        have hS : ((Finset.range t).filter fun s => p s ∉ Γ).Nonempty := ⟨0, by simp [h0, hp0, hb]⟩
        have hm := Finset.max'_mem _ hS
        rw [Finset.mem_filter, Finset.mem_range] at hm
        refine ⟨_, hm.1, hm.2, fun q hq hqt => ?_⟩
        by_contra hqΓ
        have := Finset.le_max' ((Finset.range t).filter fun s => p s ∉ Γ) q (by simp [hqt, hqΓ])
        omega
      rw [← ih s hs (by omega) hsΓ]
      obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      by_cases hsu : s = u
      · subst hsu
        rcases hpN s with he | he
        · rw [he]
        · exact (h.const _ _ hsΓ hpt he).symm
      · have hu : p u ∈ Γ := hmax u (by omega) (by omega)
        have hs1 : p (s + 1) ∈ Γ := hmax (s + 1) (by omega) (by omega)
        have ht' := h.bdry _ _ hu hpt ((hpN u).resolve_left fun he => hpt (he ▸ hu))
        have hs' := h.bdry _ _ hs1 hsΓ (((hpN s).resolve_left fun he => hsΓ (he ▸ hs1)).symm)
        have g1 := lab_spec ht'.1 (c := p ((s + u + 1) / 2)) (fun i => (hpL _ _ i).trans (by
          rw [abs_le]; push_cast; omega))
        have g2 := lab_spec hs'.1 (c := p ((s + u + 1) / 2)) (fun i => (hpL _ _ i).trans (by
          rw [abs_le]; push_cast; omega))
        rw [← ht'.2] at g1
        rw [← hs'.2] at g2
        rcases h.types _ hpt with h1 | h1 <;> rcases h.types _ hsΓ with h2 | h2 <;> rw [h1] at g1 ⊢ <;>
          rw [h2] at g2 ⊢
        · exact (h.excl _ ⟨g1, g2⟩).elim
        · exact (h.excl _ ⟨g2, g1⟩).elim
  have := key (2 * R) le_rfl (by rwa [hpn])
  rw [hpn] at this
  exact this.symm

/-- A block of `Γ` at distance at most `R` from a block outside is good, and its type is the type of the block outside. -/
lemma good (h : Walls R g Γ τ) {b b' : Site d} (hb : b ∈ Γ) (hb' : b' ∉ Γ)
    (hd : ∀ i, |b i - b' i| ≤ R) : g (τ b') b := by
  obtain ⟨p, hp0, hpn, hpL, -, hpN⟩ := exists_path b b' R hd
  have hex : ∃ s, p s ∉ Γ := ⟨R, by rwa [hpn]⟩
  classical
  have hs : p (Nat.find hex) ∉ Γ := Nat.find_spec hex
  have hsR : Nat.find hex ≤ R := Nat.find_min' hex (by rwa [hpn])
  have hs0 : Nat.find hex ≠ 0 := fun h0 => hs (by rw [h0, hp0]; exact hb)
  obtain ⟨u, hu⟩ : ∃ u, Nat.find hex = u + 1 := ⟨Nat.find hex - 1, by omega⟩
  have huΓ : p u ∈ Γ := by_contra fun hc => Nat.find_min hex (m := u) (by omega) hc
  rw [hu] at hs hsR
  have h1 := h.bdry _ _ huΓ hs ((hpN u).resolve_left fun he => hs (he ▸ huΓ))
  have h2 := lab_spec h1.1 (c := b) (fun i => by
    rw [← hp0]; exact (hpL 0 (u + 1) i).trans (by rw [abs_le]; push_cast; omega))
  rw [← h1.2] at h2
  have h3 := h.type_eq hs hb' (fun i => by
    rw [← hpn]; exact (hpL _ _ i).trans (by rw [abs_le]; push_cast; omega))
  rwa [h3] at h2

end Walls

/-! ## The partition -/

open Classical in
/-- The partition: the value is `i` if there is a block of the type `i` outside of `Γ` at distance at most `n`, and `0` if the
cube with radius `n` lies in `Γ`. -/
noncomputable def cutZ (n : ℕ) (Γ : Set (Site d)) (τ : Site d → ℕ) (b : Site d) : Fin 3 :=
  if ∃ k ∈ near d n, b + k ∉ Γ ∧ τ (b + k) = 1 then 1 else
    if ∃ k ∈ near d n, b + k ∉ Γ ∧ τ (b + k) = 2 then 2 else 0

lemma cutZ_ne_zero {n : ℕ} {Γ : Set (Site d)} {τ : Site d → ℕ} {b : Site d} (h : cutZ n Γ τ b ≠ 0) :
    ∃ c, (∀ i, |c i - b i| ≤ n) ∧ c ∉ Γ ∧ τ c = (cutZ n Γ τ b : ℕ) := by
  unfold cutZ at h ⊢
  split_ifs at h ⊢ with h1 h2
  · obtain ⟨k, hk, h3, h4⟩ := h1
    exact ⟨b + k, fun i => by simpa using mem_near.1 hk i, h3, by simpa using h4⟩
  · obtain ⟨k, hk, h3, h4⟩ := h2
    exact ⟨b + k, fun i => by simpa using mem_near.1 hk i, h3, by simpa using h4⟩
  · exact absurd rfl h

namespace Walls

variable {R : ℕ} {g : ℕ → Site d → Prop} {Γ : Set (Site d)} {τ : Site d → ℕ}

/-- The value `0` means that the cube with radius `n` lies in `Γ`. -/
lemma cutZ_eq_zero (h : Walls R g Γ τ) {n : ℕ} {b : Site d} :
    cutZ n Γ τ b = 0 ↔ ∀ c, (∀ i, |c i - b i| ≤ n) → c ∈ Γ := by
  constructor
  · intro h0 c hc
    by_contra hcΓ
    have hk : c - b ∈ near d n := mem_near.2 fun i => by simpa using hc i
    unfold cutZ at h0
    split_ifs at h0 with h1 h2
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    rcases h.types c hcΓ with e | e
    · exact h1 ⟨c - b, hk, by simpa using hcΓ, by simpa using e⟩
    · exact h2 ⟨c - b, hk, by simpa using hcΓ, by simpa using e⟩
  · intro hc
    by_contra h0
    obtain ⟨c, h1, h2, -⟩ := cutZ_ne_zero h0
    exact h2 (hc c h1)

/-- Two blocks at distance at most `D` with values `≠ 0` have the same value. -/
lemma cutZ_eq (h : Walls R g Γ τ) {n D : ℕ} (hn : 2 * n + D ≤ 2 * R) {b b' : Site d}
    (hd : ∀ i, |b' i - b i| ≤ D) (hb : cutZ n Γ τ b ≠ 0) (hb' : cutZ n Γ τ b' ≠ 0) :
    cutZ n Γ τ b = cutZ n Γ τ b' := by
  obtain ⟨c, h1, h2, h3⟩ := cutZ_ne_zero hb
  obtain ⟨c', h1', h2', h3'⟩ := cutZ_ne_zero hb'
  refine Fin.ext ?_
  rw [← h3, ← h3']
  refine h.type_eq h2 h2' fun i => ?_
  have e1 := abs_le.1 (h1 i)
  have e2 := abs_le.1 (h1' i)
  have e3 := abs_le.1 (hd i)
  rw [abs_le]; omega

/-- Outside of `Γ` the value is the type. -/
lemma cutZ_type (h : Walls R g Γ τ) {n : ℕ} (hn : n ≤ R) {b : Site d} (hb : b ∉ Γ) :
    (cutZ n Γ τ b : ℕ) = τ b := by
  have h0 : cutZ n Γ τ b ≠ 0 := fun h0 => hb (h.cutZ_eq_zero.1 h0 b fun i => by simp)
  obtain ⟨c, h1, h2, h3⟩ := cutZ_ne_zero h0
  rw [← h3]
  refine h.type_eq h2 hb fun i => (h1 i).trans ?_
  omega

/-- A block of `Γ` with the value `i ≠ 0` is good of the type `i`. -/
lemma cutZ_good (h : Walls R g Γ τ) {n : ℕ} (hn : n ≤ R) {b : Site d} (hb : b ∈ Γ) (h0 : cutZ n Γ τ b ≠ 0) :
    g (cutZ n Γ τ b : ℕ) b := by
  obtain ⟨c, h1, h2, h3⟩ := cutZ_ne_zero h0
  rw [← h3]
  refine h.good hb h2 fun i => ?_
  rw [abs_sub_comm]
  exact (h1 i).trans (by exact_mod_cast hn)

/-- If a block has the value `i ≠ 0` and a block at distance at most `D` has another value, then the first block lies in `Γ` at
a distance between `(j-1) D` and `j D` from the complement. -/
lemma cutZ_cut (h : Walls R g Γ τ) {j D : ℕ} (hj : 1 ≤ j) (hn : 2 * (j * D) + D ≤ 2 * R) {b b' : Site d}
    (hd : ∀ i, |b' i - b i| ≤ D) (hb : cutZ (j * D) Γ τ b ≠ 0) (hb' : cutZ (j * D) Γ τ b' ≠ cutZ (j * D) Γ τ b) :
    cutZ (j * D) Γ τ b' = 0 ∧ (∀ c, (∀ i, |c i - b i| ≤ ((j - 1) * D : ℕ)) → c ∈ Γ) ∧
      ¬ ∀ c, (∀ i, |c i - b i| ≤ (j * D : ℕ)) → c ∈ Γ := by
  have h0 : cutZ (j * D) Γ τ b' = 0 := by
    by_contra h0
    exact hb' (h.cutZ_eq hn hd hb h0).symm
  refine ⟨h0, fun c hc => h.cutZ_eq_zero.1 h0 c fun i => ?_, fun h1 => hb (h.cutZ_eq_zero.2 h1)⟩
  obtain ⟨j, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
  have e1 := abs_le.1 (hc i)
  have e2 := abs_le.1 (hd i)
  rw [Nat.add_sub_cancel] at e1
  rw [add_mul, one_mul, abs_le]
  omega

/-- If `Γ` is empty, then all blocks have the same value, and it is not `0`. -/
lemma cutZ_of_empty (h : Walls R g Γ τ) (hΓ : ∀ b, b ∉ Γ) {n : ℕ} (hn : n ≤ R) (b : Site d) :
    cutZ n Γ τ 0 ≠ 0 ∧ cutZ n Γ τ b = cutZ n Γ τ 0 := by
  constructor
  · intro h0
    exact hΓ 0 (h.cutZ_eq_zero.1 h0 0 fun i => by simp)
  · refine Fin.ext ?_
    rw [h.cutZ_type hn (hΓ _), h.cutZ_type hn (hΓ _)]
    obtain ⟨p, hp0, hpn, -, -, hpN⟩ := exists_path 0 b (∑ i, (b i).natAbs) (fun i => by
      have := Finset.single_le_sum (f := fun i => (b i).natAbs) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [abs_le]
      simp only [Pi.zero_apply]
      omega)
    have : ∀ s, τ (p s) = τ 0 := by
      intro s
      induction s with
      | zero => rw [hp0]
      | succ s ih =>
        rcases hpN s with h' | h'
        · rw [← h', ih]
        · rw [← ih, h.const _ _ (hΓ _) (hΓ _) h']
    rw [← hpn]
    exact this _

end Walls

end VdW
