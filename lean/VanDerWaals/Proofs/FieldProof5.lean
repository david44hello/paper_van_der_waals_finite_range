-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.GridProof
public import VanDerWaals.Proofs.Field

/-!
# The cube of blocks, its boundary and the number of patterns
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace VdW

variable {d : ℕ}

/-! ## The cube -/

/-- Different indices give different blocks of the cube. -/
theorem boxSite_injective {K : ℕ} : Function.Injective (boxSite (d := d) (K := K)) := by
  intro b b' h
  funext i
  have := congrFun h i
  simp only [boxSite] at this
  exact Fin.ext (by exact_mod_cast this)

open Classical in
/-- The cube of `K^d` blocks. -/
noncomputable def blockCube (d K : ℕ) : Finset (Site d) := Finset.univ.image (boxSite (d := d) (K := K))

/-- The cube consists of the blocks with coordinates in `{0, …, K-1}`. -/
theorem mem_box {K : ℕ} {b : Site d} : b ∈ blockCube d K ↔ ∀ i, 0 ≤ b i ∧ b i < K := by
  classical
  simp only [blockCube, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩ i
    have := (b i).2
    simp only [boxSite]
    omega
  · intro h
    refine ⟨fun i => ⟨(b i).toNat, by have := h i; omega⟩, ?_⟩
    funext i
    have := h i
    simp only [boxSite]
    omega

/-- Each `boxSite b` lies in the cube. -/
theorem boxSite_mem {K : ℕ} (b : Fin d → Fin K) : boxSite b ∈ blockCube d K := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- The cube has `K^d` blocks. -/
theorem card_box (d K : ℕ) : (blockCube d K).card = K ^ d := by
  classical
  rw [blockCube, Finset.card_image_of_injective _ boxSite_injective]
  simp

/-- The cube is connected. -/
theorem box_conn {K : ℕ} {x y : Site d} (hx : x ∈ blockCube d K) (hy : y ∈ blockCube d K) :
    Conn (blockCube d K : Set (Site d)) x y := by
  refine conn_box' fun z hz => ?_
  rw [Finset.mem_coe, mem_box] at *
  intro i
  have h1 := hx i
  have h2 := hy i
  have h3 := hz i
  constructor <;> omega

/-! ## The boundary -/

open Classical in
/-- The blocks of the cube with a coordinate `0` or `K - 1`. -/
noncomputable def bdry (d K : ℕ) : Finset (Site d) :=
  (blockCube d K).filter fun b => ∃ i, b i = 0 ∨ b i = K - 1

/-- The neighbors of a block of the cube that does not lie in the boundary lie in the cube. -/
theorem mem_box_of_nb {K : ℕ} {x y : Site d} (hx : x ∈ blockCube d K) (hx' : x ∉ bdry d K) (h : Nb x y) :
    y ∈ blockCube d K := by
  classical
  rw [mem_box] at hx ⊢
  intro i
  have h1 := hx i
  have h2 := abs_le.1 (h.2 i)
  have h3 : ¬ (x i = 0 ∨ x i = K - 1) := fun h3 =>
    hx' (Finset.mem_filter.2 ⟨mem_box.2 hx, i, h3⟩)
  push Not at h3
  constructor <;> omega

/-- A face of the cube has `K^(d-1)` blocks. -/
theorem card_face (K : ℕ) (i : Fin d) (e : ℤ) :
    (Fintype.piFinset (Function.update (fun _ : Fin d => Finset.Ico (0 : ℤ) K) i {e})).card = K ^ (d - 1) := by
  classical
  rw [Fintype.card_piFinset]
  have h1 : ∀ j, (Function.update (fun _ : Fin d => Finset.Ico (0 : ℤ) K) i {e} j).card =
      Function.update (fun _ : Fin d => K) i 1 j := by
    intro j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp [Finset.card_sdiff]

/-- The number of blocks of the boundary. -/
theorem card_bdry (d K : ℕ) : (bdry d K).card ≤ 2 * d * K ^ (d - 1) := by
  classical
  let face : Fin d → ℤ → Finset (Site d) := fun i e =>
    Fintype.piFinset (Function.update (fun _ : Fin d => Finset.Ico (0 : ℤ) K) i {e})
  have hsub : bdry d K ⊆ Finset.univ.biUnion fun i => face i 0 ∪ face i (K - 1) := by
    intro b hb
    obtain ⟨h1, i, h2⟩ := Finset.mem_filter.1 hb
    rw [mem_box] at h1
    have key : ∀ e, b i = e → b ∈ face i e := by
      intro e he
      refine Fintype.mem_piFinset.2 fun j => ?_
      by_cases h : j = i
      · subst h; simp [he]
      · rw [Function.update_of_ne h, Finset.mem_Ico]
        exact h1 j
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union.2 ?_⟩
    exact h2.imp (key 0) (key _)
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _ (2 * K ^ (d - 1))
    fun i _ => ?_).trans (le_of_eq ?_))
  · refine (Finset.card_union_le _ _).trans ?_
    simp only [face]
    rw [card_face, card_face]
    omega
  · rw [Finset.card_univ, Fintype.card_fin]
    ring

/-! ## Patterns -/

open Classical in
/-- The patterns that are constant on neighbors outside of `g`. -/
noncomputable def pat (d K : ℕ) (g : Finset (Site d)) : Finset ((Fin d → Fin K) → Fin 3) :=
  Finset.univ.filter fun z => ∀ b b', boxSite b ∉ g → boxSite b' ∉ g → Nb (boxSite b) (boxSite b') → z b = z b'

/-- The number of blocks that are equal to or neighbors of a given block. -/
theorem card_near (K : ℕ) (x : Site d) :
    {b : Fin d → Fin K | ∀ i, |boxSite b i - x i| ≤ 1}.ncard ≤ 3 ^ d := by
  classical
  rw [← ncard_image_of_injective _ (boxSite_injective (d := d) (K := K))]
  have h1 : boxSite '' {b : Fin d → Fin K | ∀ i, |boxSite b i - x i| ≤ 1} ⊆
      (Fintype.piFinset fun i => Finset.Icc (x i - 1) (x i + 1) : Finset (Site d)) := by
    rintro _ ⟨b, hb, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have := abs_le.1 (hb i)
    rw [Finset.mem_Icc]
    constructor <;> omega
  refine (ncard_le_ncard h1 (Finset.finite_toSet _)).trans ?_
  rw [ncard_coe_finset, Fintype.card_piFinset]
  have : ∀ i, (Finset.Icc (x i - 1) (x i + 1)).card = 3 := fun i => by rw [Int.card_Icc]; omega
  simp [this]

/-- The number of patterns that are constant on neighbors outside of `g`. -/
theorem card_pat {K : ℕ} (hK : 1 ≤ K) (g : Finset (Site d)) :
    (pat d K g).card ≤ 3 ^ (3 ^ d * g.card + 1) := by
  classical
  let o : Fin d → Fin K := fun _ => ⟨0, hK⟩
  let N : Finset (Fin d → Fin K) :=
    insert o (g.biUnion fun x => Finset.univ.filter fun b => ∀ i, |boxSite b i - x i| ≤ 1)
  have hN : N.card ≤ 3 ^ d * g.card + 1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    rw [mul_comm]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun x _ => ?_
    have := card_near (d := d) K x
    rwa [ncard_eq_toFinset_card', toFinset_setOf] at this
  -- each block outside of `g` is connected, outside of `g`, with a block of `N`
  have hconn : ∀ b : Fin d → Fin K, boxSite b ∉ g →
      ∃ n ∈ N, Conn {x | x ∈ blockCube d K ∧ x ∉ g} (boxSite b) (boxSite n) := by
    intro b hb
    by_contra hcon
    push Not at hcon
    refine hcon o (Finset.mem_insert_self _ _) ?_
    refine (box_conn (boxSite_mem b) (boxSite_mem o)).ind
      (P := fun z => Conn {x | x ∈ blockCube d K ∧ x ∉ g} (boxSite b) z) (Conn.refl ⟨boxSite_mem b, hb⟩) ?_
    intro u v _ huv hv hu
    by_cases hvg : v ∈ g
    · exfalso
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hu.right.1
      refine hcon n (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨v, hvg, ?_⟩)) hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, huv.2⟩
    · exact hu.step huv ⟨hv, hvg⟩
  have hval : ∀ z ∈ pat d K g, ∀ b n : Fin d → Fin K,
      Conn {x | x ∈ blockCube d K ∧ x ∉ g} (boxSite b) (boxSite n) → z b = z n := by
    intro z hz b n h
    have h1 := h.eq_of (Function.extend boxSite z fun _ => 0) (by
      rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩ huv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hv
      rw [boxSite_injective.extend_apply, boxSite_injective.extend_apply]
      exact (Finset.mem_filter.1 hz).2 u v hu' hv' huv)
    rwa [boxSite_injective.extend_apply, boxSite_injective.extend_apply] at h1
  have hinj : InjOn (fun (z : (Fin d → Fin K) → Fin 3) (n : N) => z n) (pat d K g : Set _) := by
    intro z hz z' hz' h
    have hzz : ∀ n ∈ N, z n = z' n := fun n hn => congrFun h ⟨n, hn⟩
    funext b
    by_cases hb : boxSite b ∈ g
    · refine hzz b (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨_, hb, ?_⟩))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => by simp⟩
    · obtain ⟨n, hn, h1⟩ := hconn b hb
      rw [hval z hz b n h1, hval z' hz' b n h1, hzz n hn]
  calc (pat d K g).card ≤ (Finset.univ : Finset (N → Fin 3)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
    _ = 3 ^ N.card := by simp
    _ ≤ 3 ^ (3 ^ d * g.card + 1) := Nat.pow_le_pow_right (by norm_num) hN

end VdW
