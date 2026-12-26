-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import VanDerWaals.Proofs.Grid

/-!
# Hulls of walls and the types of the domains

Proofs of `HullBound` and `DomainTypes`.
-/

@[expose] public section

open Set

namespace VdW

variable {d : ℕ}

/-! ## Connection in a set -/

/-- Neighbors are symmetric. -/
theorem Nb.symm {b b' : Site d} (h : Nb b b') : Nb b' b :=
  ⟨h.1.symm, fun i => by rw [abs_sub_comm]; exact h.2 i⟩

/-- The first block of a connection lies in the set. -/
theorem Conn.left {A : Set (Site d)} {x y : Site d} (h : Conn A x y) : x ∈ A := h.1

/-- The last block of a connection lies in the set. -/
theorem Conn.right {A : Set (Site d)} {x y : Site d} (h : Conn A x y) : y ∈ A := by
  obtain ⟨hx, hp⟩ := h
  induction hp with
  | refl => exact hx
  | tail _ h2 _ => exact h2.2

/-- A block of `A` is connected with itself. -/
theorem Conn.refl {A : Set (Site d)} {x : Site d} (h : x ∈ A) : Conn A x x :=
  ⟨h, Relation.ReflTransGen.refl⟩

/-- Connections can be joined. -/
theorem Conn.trans {A : Set (Site d)} {x y z : Site d} (h : Conn A x y) (h' : Conn A y z) :
    Conn A x z := ⟨h.1, h.2.trans h'.2⟩

/-- A connection can be extended by a neighbor in the set. -/
theorem Conn.step {A : Set (Site d)} {x y z : Site d} (h : Conn A x y) (h' : Nb y z)
    (hz : z ∈ A) : Conn A x z := ⟨h.1, h.2.tail ⟨h', hz⟩⟩

/-- Two neighbors in `A` are connected in `A`. -/
theorem Conn.of_nb {A : Set (Site d)} {x y : Site d} (hx : x ∈ A) (hy : y ∈ A) (h : Nb x y) :
    Conn A x y := (Conn.refl hx).step h hy

/-- Induction along a connection. -/
theorem Conn.ind {A : Set (Site d)} {x y : Site d} (h : Conn A x y) {P : Site d → Prop}
    (h0 : P x) (h1 : ∀ u v, Conn A x u → Nb u v → v ∈ A → P u → P v) : P y := by
  obtain ⟨hx, hp⟩ := h
  induction hp with
  | refl => exact h0
  | tail hp h2 ih => exact h1 _ _ ⟨hx, hp⟩ h2.1 h2.2 ih

/-- Connection is symmetric. -/
theorem Conn.symm {A : Set (Site d)} {x y : Site d} (h : Conn A x y) : Conn A y x :=
  h.ind (P := fun z => Conn A z x) (Conn.refl h.1)
    fun _ _ hu huv hv ih => (Conn.of_nb hv hu.right huv.symm).trans ih

/-- Connection is monotone in the set. -/
theorem Conn.mono {A B : Set (Site d)} (hAB : A ⊆ B) {x y : Site d} (h : Conn A x y) :
    Conn B x y :=
  h.ind (P := fun z => Conn B x z) (Conn.refl (hAB h.1)) fun _ _ _ huv hv ih => ih.step huv (hAB hv)

/-- A connection in `A` that starts at `x` stays in the component of `x`. -/
theorem Conn.in_comp {A : Set (Site d)} {x y : Site d} (h : Conn A x y) :
    Conn {z | Conn A x z} x y :=
  h.ind (P := fun z => Conn {z | Conn A x z} x z) (Conn.refl (Conn.refl h.1))
    fun _ _ hu huv hv ih => ih.step huv (hu.step huv hv)

/-- If each block that is connected with `x` in `A` lies in `B`, a connection in `A` is one in `B`. -/
theorem Conn.into {A B : Set (Site d)} {x y : Site d} (h : Conn A x y)
    (hB : ∀ z, Conn A x z → z ∈ B) : Conn B x y :=
  h.in_comp.mono fun z hz => hB z hz

/-- A function that is constant on neighbors in `A` is constant on connected blocks. -/
theorem Conn.eq_of {A : Set (Site d)} {x y : Site d} (h : Conn A x y) {α : Type*} (g : Site d → α)
    (hg : ∀ u v, u ∈ A → v ∈ A → Nb u v → g u = g v) : g x = g y :=
  h.ind (P := fun z => g x = g z) rfl fun _ _ hu huv hv ih => ih.trans (hg _ _ hu.right hv huv)

/-- Two blocks are connected in each set that contains the box between them. -/
theorem conn_box {A : Set (Site d)} {y : Site d} : ∀ (n : ℕ) (x : Site d),
    (∀ i, x i - y i ≤ n ∧ y i - x i ≤ n) →
    (∀ z : Site d, (∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)) → z ∈ A) → Conn A x y := by
  intro n
  induction n with
  | zero =>
    intro x hx hA
    have hxy : x = y := by
      funext i
      have := hx i
      push_cast at this
      omega
    subst hxy
    exact Conn.refl (hA x fun i => by simp)
  | succ n ih =>
    intro x hx hA
    by_cases hxy : x = y
    · subst hxy
      exact Conn.refl (hA x fun i => by simp)
    let x' : Site d := fun i => if x i < y i then x i + 1 else if y i < x i then x i - 1 else x i
    have hx' : ∀ i, x' i = if x i < y i then x i + 1 else if y i < x i then x i - 1 else x i :=
      fun i => rfl
    have hne : x ≠ x' := by
      intro h
      apply hxy
      funext i
      have h1 := congrFun h i
      rw [hx'] at h1
      split_ifs at h1 <;> omega
    have hnb : Nb x x' := by
      refine ⟨hne, fun i => ?_⟩
      rw [hx', abs_le]
      split_ifs <;> constructor <;> omega
    have h1 : Conn A x' y := by
      apply ih
      · intro i
        have := hx i
        rw [hx']
        push_cast at this
        split_ifs <;> constructor <;> omega
      · intro z hz
        apply hA
        intro i
        have := hz i
        rw [hx'] at this
        split_ifs at this <;> constructor <;> omega
    exact (Conn.of_nb (hA x fun i => by simp) h1.left hnb).trans h1

/-- Two blocks are connected in each set that contains the box between them. -/
theorem conn_box' {A : Set (Site d)} {x y : Site d}
    (hA : ∀ z : Site d, (∀ i, min (x i) (y i) ≤ z i ∧ z i ≤ max (x i) (y i)) → z ∈ A) :
    Conn A x y := by
  refine conn_box (∑ i, (x i - y i).natAbs) x (fun i => ?_) hA
  have : (x i - y i).natAbs ≤ ∑ i, (x i - y i).natAbs :=
    Finset.single_le_sum (f := fun i => (x i - y i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

/-- A connection from a block of `A` to a block outside of `A` leaves `A` at some place. -/
theorem exists_exit {A : Set (Site d)} {x y : Site d} (hx : x ∈ A) (hy : y ∉ A) :
    ∃ u v, Conn A x u ∧ Nb u v ∧ v ∉ A := by
  have h : Conn univ x y := conn_box' fun _ _ => mem_univ _
  by_contra hcon
  push Not at hcon
  exact hy (h.ind (P := fun z => Conn A x z) (Conn.refl hx)
    fun u v _ huv _ ih => ih.step huv (hcon u v ih huv)).right

/-! ## Infinite components -/

/-- A block has an infinite component in each set that contains the upper half space in direction `i`. -/
theorem infinite_up {A : Set (Site d)} {x : Site d} (i : Fin d) (hA : ∀ z : Site d, x i ≤ z i → z ∈ A) :
    {y | Conn A x y}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => Function.update x i (x i + k)) ?_ ?_
  · intro k l hkl
    have := congrFun hkl i
    simpa using this
  · intro k
    refine conn_box' fun z hz => hA z ?_
    have := (hz i).1
    simp only [Function.update_self] at this
    omega

/-- A block has an infinite component in each set that contains the lower half space in direction `i`. -/
theorem infinite_down {A : Set (Site d)} {x : Site d} (i : Fin d)
    (hA : ∀ z : Site d, z i ≤ x i → z ∈ A) : {y | Conn A x y}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => Function.update x i (x i - k)) ?_ ?_
  · intro k l hkl
    have := congrFun hkl i
    simpa using this
  · intro k
    refine conn_box' fun z hz => hA z ?_
    have := (hz i).2
    simp only [Function.update_self] at this
    omega

/-! ## Hulls -/

/-- A block lies in the hull of `w` if and only if its component in the complement of `w` is finite
(this component is empty for the blocks of `w`). -/
theorem mem_hull {w : Set (Site d)} {b : Site d} : b ∈ hull w ↔ {b' | Conn wᶜ b b'}.Finite := by
  constructor
  · rintro (h | h)
    · have : {b' | Conn wᶜ b b'} = ∅ := by
        ext z
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        exact fun hz => hz.left h
      rw [this]
      exact finite_empty
    · exact h
  · exact fun h => Or.inr h

/-- `w` lies in its hull. -/
theorem sub_hull (w : Set (Site d)) : w ⊆ hull w := fun _ h => Or.inl h

/-- The hull contains with a block all blocks that are connected with it in the complement of `w`. -/
theorem hull_conn {w : Set (Site d)} {x y : Site d} (hx : x ∈ hull w) (h : Conn wᶜ x y) :
    y ∈ hull w := by
  rw [mem_hull] at hx ⊢
  exact hx.subset fun z hz => h.trans hz

/-- If `x` lies in the hull of `w` and its neighbor `y` does not, then `x` lies in `w`. -/
theorem mem_of_nb_hull {w : Set (Site d)} {x y : Site d} (hx : x ∈ hull w) (hy : y ∉ hull w)
    (h : Nb x y) : x ∈ w := by
  by_contra hxw
  exact hy (hull_conn hx (Conn.of_nb hxw (fun hyw => hy (sub_hull w hyw)) h))

/-- If a block outside of the hull of `w` is connected with `z` in the complement of `w`, then `z` lies outside of the hull. -/
theorem not_mem_hull_conn {w : Set (Site d)} {x z : Site d} (hx : x ∉ hull w) (h : Conn wᶜ x z) :
    z ∉ hull w := fun hz => hx (hull_conn hz h.symm)

/-- The hull of a connected set is connected. -/
theorem hull_isConn {w : Set (Site d)} (hw : IsConn w) {x y : Site d} (hx : x ∈ hull w)
    (hy : y ∈ hull w) : Conn (hull w) x y := by
  obtain ⟨⟨p, hp⟩, hc⟩ := hw
  have key : ∀ z ∈ hull w, Conn (hull w) z p := by
    intro z hz
    by_cases hzw : z ∈ w
    · exact (hc z hzw p hp).mono (sub_hull w)
    · obtain ⟨u, v, hzu, huv, hv⟩ := exists_exit (A := wᶜ) (x := z) (y := p) hzw (fun h => h hp)
      have hv' : v ∈ w := by simpa using hv
      have h1 : Conn (hull w) z u := hzu.into fun q hq => hull_conn hz hq
      exact (h1.step huv (sub_hull w hv')).trans ((hc v hv' p hp).mono (sub_hull w))
  exact (key x hx).trans (key y hy).symm

/-- A connected set that does not meet `w` and has a block in the hull of `w` lies in the hull of `w`. -/
theorem sub_hull_of_mem {w v : Set (Site d)} (hv : ∀ x ∈ v, ∀ y ∈ v, Conn v x y) (hd : v ⊆ wᶜ)
    {x : Site d} (hx : x ∈ v) (hxw : x ∈ hull w) : v ⊆ hull w :=
  fun y hy => hull_conn hxw ((hv x hx y hy).mono hd)

/-- The hull of a set that lies in the hull of `w` lies in the hull of `w`. -/
theorem hull_sub_hull {w v : Set (Site d)} (hv : v ⊆ hull w) : hull v ⊆ hull w := by
  intro y hy
  by_contra hyw
  have h1 : ¬ {z | Conn wᶜ y z}.Finite := fun h => hyw (mem_hull.2 h)
  apply h1
  refine (mem_hull.1 hy).subset fun z hz => ?_
  exact Conn.into hz fun q hq hqv => not_mem_hull_conn hyw hq (hv hqv)

/-- The hulls of two connected disjoint sets are nested if they have a common block. -/
theorem hull_nested {w v : Set (Site d)} (hw : IsConn w) (hv : IsConn v) (hd : Disjoint w v)
    {x : Site d} (hxw : x ∈ hull w) (hxv : x ∈ hull v) : hull w ⊆ hull v ∨ hull v ⊆ hull w := by
  have hwv : w ⊆ vᶜ := hd.subset_compl_right
  have hvw : v ⊆ wᶜ := hd.subset_compl_left
  by_cases h1 : ∃ y ∈ v, y ∈ hull w
  · obtain ⟨y, hy, hyw⟩ := h1
    exact Or.inr (hull_sub_hull (sub_hull_of_mem hv.2 hvw hy hyw))
  · push Not at h1
    left
    apply hull_sub_hull
    have h2 : hull w ⊆ vᶜ := fun y hy hyv => h1 y hyv hy
    intro y hy
    exact hull_conn hxv ((hull_isConn hw hxw (sub_hull w hy)).mono h2)

/-! ## The bound for the hull -/

/-- On a connected set each coordinate takes all values between two of its values. -/
theorem coord_between {w : Set (Site d)} {x y : Site d} (h : Conn w x y) (i : Fin d) (c : ℤ)
    (h1 : min (x i) (y i) ≤ c) (h2 : c ≤ max (x i) (y i)) : ∃ z ∈ w, z i = c := by
  revert h1 h2
  refine h.ind (P := fun y => min (x i) (y i) ≤ c → c ≤ max (x i) (y i) → ∃ z ∈ w, z i = c) ?_ ?_
  · intro h1 h2
    exact ⟨x, h.left, by simp at h1 h2; omega⟩
  · intro u v hu huv hv ih h1 h2
    by_cases hc : v i = c
    · exact ⟨v, hv, hc⟩
    · have h3 := abs_le.1 (huv.2 i)
      exact ih (by omega) (by omega)

/-- A finite connected set lies in a cube with side `w.ncard`. -/
theorem exists_cube {w : Set (Site d)} (hw : IsConn w) (hf : w.Finite) :
    ∃ m M : Site d, w ⊆ Icc m M ∧ ∀ i, M i + 1 - m i ≤ w.ncard := by
  have key : ∀ i : Fin d, ∃ m M : ℤ, (∀ z ∈ w, m ≤ z i ∧ z i ≤ M) ∧ M + 1 - m ≤ w.ncard := by
    intro i
    obtain ⟨a, ha, hamin⟩ := hf.exists_minimalFor (fun z : Site d => z i) w hw.1
    obtain ⟨b, hb, hbmax⟩ := hf.exists_maximalFor (fun z : Site d => z i) w hw.1
    refine ⟨a i, b i, fun z hz => ⟨?_, ?_⟩, ?_⟩
    · rcases le_total (a i) (z i) with h | h
      · exact h
      · exact hamin hz h
    · rcases le_total (z i) (b i) with h | h
      · exact h
      · exact hbmax hz h
    · have hsub : Icc (a i) (b i) ⊆ (fun z : Site d => z i) '' w := by
        intro c hc
        obtain ⟨z, hz, hzc⟩ := coord_between (hw.2 a ha b hb) i c
          ((min_le_left _ _).trans hc.1) (hc.2.trans (le_max_right _ _))
        exact ⟨z, hz, hzc⟩
      have h1 := (ncard_le_ncard hsub (hf.image _)).trans (ncard_image_le hf)
      have h2 : (Icc (a i) (b i)).ncard = (b i + 1 - a i).toNat := by
        rw [← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc]
      rw [h2] at h1
      omega
  choose m M h1 h2 using key
  exact ⟨m, M, fun z hz => ⟨fun i => (h1 i z hz).1, fun i => (h1 i z hz).2⟩, h2⟩

/-- If `w` lies in a box, its hull lies in this box. -/
theorem hull_sub_Icc {w : Set (Site d)} {m M : Site d} (h : w ⊆ Icc m M) : hull w ⊆ Icc m M := by
  intro b hb
  by_contra hcon
  have h1 := mem_hull.1 hb
  have h2 : ∃ i, b i < m i ∨ M i < b i := by
    by_contra h3
    push Not at h3
    exact hcon ⟨fun i => (h3 i).1, fun i => (h3 i).2⟩
  obtain ⟨i, hi | hi⟩ := h2
  · refine infinite_down (A := wᶜ) (x := b) i (fun z hz hzw => ?_) h1
    have : m i ≤ z i := (h hzw).1 i
    omega
  · refine infinite_up (A := wᶜ) (x := b) i (fun z hz hzw => ?_) h1
    have : z i ≤ M i := (h hzw).2 i
    omega

/-- The hull of a finite connected set with `n` blocks lies in a cube with side `n`. -/
theorem hullBound : HullBound := by
  intro d _ w hw hf
  obtain ⟨m, M, h1, h2⟩ := exists_cube hw hf
  have h3 := hull_sub_Icc h1
  refine ⟨(finite_Icc m M).subset h3, (ncard_le_ncard h3 (finite_Icc m M)).trans ?_⟩
  rw [← Finset.coe_Icc, ncard_coe_finset, Pi.card_Icc]
  calc ∏ i, (Finset.Icc (m i) (M i)).card ≤ ∏ _i : Fin d, w.ncard := by
        refine Finset.prod_le_prod' fun i _ => ?_
        rw [Int.card_Icc]
        have := h2 i
        omega
    _ = w.ncard ^ d := by simp

/-! ## Functions on pairs of neighbors -/

/-- Equal or neighboring blocks. -/
def Nb' (x y : Site d) : Prop := ∀ i, x i - y i ≤ 1 ∧ y i - x i ≤ 1

/-- Neighbors are equal or neighboring. -/
theorem Nb.nb' {x y : Site d} (h : Nb x y) : Nb' x y := fun i => by
  have := abs_le.1 (h.2 i)
  constructor <;> omega

/-- Equal or neighboring blocks that are different are neighbors. -/
theorem Nb'.nb {x y : Site d} (h : Nb' x y) (hne : x ≠ y) : Nb x y :=
  ⟨hne, fun i => abs_le.2 (by have := h i; constructor <;> omega)⟩

/-- One step of all coordinates to `0`. -/
def toZero (x : Site d) : Site d := fun i => if x i < 0 then x i + 1 else if 0 < x i then x i - 1 else 0

/-- The step to `0` keeps equal or neighboring blocks equal or neighboring. -/
theorem Nb'.toZero {x y : Site d} (h : Nb' x y) : Nb' (toZero x) (toZero y) := by
  intro i
  have := h i
  simp only [VdW.toZero]
  split_ifs <;> constructor <;> omega

/-- `x`, `y` and their steps to `0` have a common neighbor. -/
theorem Nb'.exists_mid {x y : Site d} (h : Nb' x y) :
    ∃ z, Nb' x z ∧ Nb' y z ∧ Nb' (VdW.toZero x) z ∧ Nb' (VdW.toZero y) z := by
  refine ⟨fun i => if 0 < x i ∨ 0 < y i then max (x i) (y i) - 1 else min (x i) (y i) + 1,
    ?_, ?_, ?_, ?_⟩ <;>
  · intro i
    have := h i
    simp only [VdW.toZero]
    split_ifs <;> constructor <;> omega

/-- A block is equal to or a neighbor of its step to `0`. -/
theorem nb'_toZero (x : Site d) : Nb' x (toZero x) := by
  intro i
  simp only [toZero]
  split_ifs <;> constructor <;> omega

/-- After sufficiently many steps the block `0` is reached. -/
theorem toZero_iterate (x : Site d) (k : ℕ) (i : Fin d) :
    ((toZero^[k] x) i).natAbs = (x i).natAbs - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [toZero]
    split_ifs <;> omega

/-- The number of steps that is sufficient to reach `0`. -/
def size (x : Site d) : ℕ := ∑ i, (x i).natAbs

/-- After `size x` steps the block `0` is reached. -/
theorem toZero_iterate_eq (x : Site d) {k : ℕ} (hk : size x ≤ k) : toZero^[k] x = 0 := by
  funext i
  have h1 := toZero_iterate x k i
  have h2 : (x i).natAbs ≤ size x :=
    Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [Pi.zero_apply]
  omega

/-- A function on pairs of neighbors whose sum over each triangle is `0` is a gradient (mod 2). -/
theorem exists_grad (f : Site d → Site d → ZMod 2)
    (tri : ∀ x y z, Nb' x y → Nb' y z → Nb' x z → f x y + f y z + f x z = 0) :
    ∃ g : Site d → ZMod 2, ∀ x y, Nb' x y → f x y = g x + g y := by
  have two : (2 : ZMod 2) = 0 := rfl
  have nrefl : ∀ x : Site d, Nb' x x := fun x i => by constructor <;> omega
  have nsymm : ∀ {x y : Site d}, Nb' x y → Nb' y x := fun h i => ⟨(h i).2, (h i).1⟩
  have hself : ∀ x, f x x = 0 := fun x => by
    linear_combination tri x x x (nrefl x) (nrefl x) (nrefl x) - f x x * two
  have hsymm : ∀ x y, Nb' x y → f x y = f y x := fun x y h => by
    linear_combination tri x y x h (nsymm h) (nrefl x) - hself x - f y x * two
  have quad : ∀ x y, Nb' x y →
      f x y = f x (toZero x) + f y (toZero y) + f (toZero x) (toZero y) := by
    intro x y h
    obtain ⟨z, h1, h2, h3, h4⟩ := h.exists_mid
    have t1 := tri x y z h h2 h1
    have t2 := tri y (toZero y) z (nb'_toZero y) h4 h2
    have t3 := tri (toZero x) (toZero y) z h.toZero h4 h3
    have t4 := tri x (toZero x) z (nb'_toZero x) h3 h1
    linear_combination t1 + t2 + t3 + t4 -
      (f x z + f y z + f (toZero x) z + f (toZero y) z + f x (toZero x) + f y (toZero y)
        + f (toZero x) (toZero y)) * two
  let s : ℕ → Site d → ZMod 2 := fun n x => ∑ k ∈ Finset.range n, f (toZero^[k] x) (toZero^[k + 1] x)
  have hs : ∀ (n : ℕ) (x y : Site d), Nb' x y →
      Nb' (toZero^[n] x) (toZero^[n] y) ∧ f x y = s n x + s n y + f (toZero^[n] x) (toZero^[n] y) := by
    intro n x y h
    induction n with
    | zero => exact ⟨h, by simp [s]⟩
    | succ n ih =>
      have h1 := quad _ _ ih.1
      simp only [← Function.iterate_succ_apply' toZero] at h1
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ih.1.toZero
      · simp only [s, Finset.sum_range_succ]
        rw [ih.2, h1]
        simp only [s]
        ring
  have hstab : ∀ (x : Site d) (n : ℕ), size x ≤ n → s n x = s (size x) x := by
    intro x n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have h1 : s (n + 1) x = s n x + f (toZero^[n] x) (toZero^[n + 1] x) := Finset.sum_range_succ _ _
      rw [h1, ih, toZero_iterate_eq x hn, toZero_iterate_eq x (hn.trans n.le_succ), hself, add_zero]
  refine ⟨fun x => s (size x) x, fun x y h => ?_⟩
  have h1 := (hs (max (size x) (size y)) x y h).2
  rw [hstab x _ (le_max_left _ _), hstab y _ (le_max_right _ _),
    toZero_iterate_eq x (le_max_left _ _), toZero_iterate_eq y (le_max_right _ _), hself,
    add_zero] at h1
  exact h1

/-! ## The complement of a hull -/

/-- The complement of a cube is connected if `2 ≤ d`. -/
theorem conn_compl_cube (hd : 2 ≤ d) {A : Set (Site d)} (N : ℤ) (hN : 0 ≤ N)
    (hA : ∀ z : Site d, (∃ i, N < z i ∨ z i < -N) → z ∈ A) {x y : Site d}
    (hx : ∃ i, N < x i ∨ x i < -N) (hy : ∃ i, N < y i ∨ y i < -N) : Conn A x y := by
  have key : ∀ x : Site d, (∃ i, N < x i ∨ x i < -N) → Conn A x (fun _ => N + 1) := by
    intro x ⟨i, hi⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ i := by
      have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
      exact exists_ne i
    have h1 : Conn A x (Function.update (fun _ => N + 1) i (x i)) := by
      refine conn_box' fun z hz => hA z ⟨i, ?_⟩
      have := hz i
      simp only [Function.update_self] at this
      omega
    have h2 : Conn A (Function.update (fun _ => N + 1) i (x i)) (fun _ => N + 1) := by
      refine conn_box' fun z hz => hA z ⟨j, ?_⟩
      have := hz j
      rw [Function.update_of_ne hj] at this
      omega
    exact h1.trans h2
  exact (key x hx).trans (key y hy).symm

/-- A finite set lies in a cube around `0`. -/
theorem exists_big_cube {w : Set (Site d)} (hf : w.Finite) :
    ∃ N : ℤ, 0 ≤ N ∧ ∀ z ∈ w, ∀ i, -N ≤ z i ∧ z i ≤ N := by
  obtain ⟨N, hN⟩ := (hf.image size).bddAbove
  refine ⟨N, by omega, fun z hz i => ?_⟩
  have h1 : size z ≤ N := hN (mem_image_of_mem _ hz)
  have h2 : (z i).natAbs ≤ size z :=
    Finset.single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The complement of the hull of a finite set is connected if `2 ≤ d`. -/
theorem compl_hull_conn (hd : 2 ≤ d) {w : Set (Site d)} (hf : w.Finite) {x y : Site d}
    (hx : x ∉ hull w) (hy : y ∉ hull w) : Conn (hull w)ᶜ x y := by
  obtain ⟨N, hN, hw⟩ := exists_big_cube hf
  have far : ∀ x : Site d, x ∉ hull w → ∃ z, Conn wᶜ x z ∧ ∃ i, N < z i ∨ z i < -N := by
    intro x hx
    by_contra hcon
    push Not at hcon
    apply hx
    rw [mem_hull]
    exact (finite_Icc (fun _ => -N : Site d) (fun _ => N)).subset
      fun z hz => ⟨fun i => (hcon z hz i).2, fun i => (hcon z hz i).1⟩
  obtain ⟨x', hx1, hx2⟩ := far x hx
  obtain ⟨y', hy1, hy2⟩ := far y hy
  have h1 : Conn wᶜ x' y' := by
    refine conn_compl_cube hd N hN (fun z hz hzw => ?_) hx2 hy2
    obtain ⟨i, hi⟩ := hz
    have := hw z hzw i
    omega
  exact Conn.into ((hx1.trans h1).trans hy1.symm) fun z hz => not_mem_hull_conn hx hz

/-- All blocks outside of the hull of `w` that have a neighbor in the hull have the same label. -/
theorem outer_label (hd : 2 ≤ d) {w : Set (Site d)} (hw : IsConn w) (hf : w.Finite) (t : Site d → ℕ)
    (ht : ∀ b b', Nb b b' → t b ≠ 0 → t b' ≠ 0 → t b = t b')
    (h0 : ∀ x ∈ hull w, ∀ y, y ∉ hull w → Nb x y → t y ≠ 0) {x y x' y' : Site d}
    (hx : x ∈ hull w) (hy : y ∉ hull w) (hxy : Nb x y)
    (hx' : x' ∈ hull w) (hy' : y' ∉ hull w) (hxy' : Nb x' y') : t y = t y' := by
  classical
  let f : Site d → Site d → ZMod 2 := fun a b =>
    if (a ∈ hull w ∧ b ∉ hull w ∧ t b = t y) ∨ (b ∈ hull w ∧ a ∉ hull w ∧ t a = t y) then 1 else 0
  have two : (1 : ZMod 2) + 1 = 0 := rfl
  have nsymm : ∀ {x y : Site d}, Nb' x y → Nb' y x := fun h i => ⟨(h i).2, (h i).1⟩
  -- two blocks outside of the hull that are neighbors or equal and have a common neighbor in the hull
  have same : ∀ a b c, a ∈ hull w → b ∉ hull w → c ∉ hull w → Nb' a b → Nb' a c → Nb' b c →
      t b = t c := by
    intro a b c ha hb hc hab hac hbc
    by_cases hbc' : b = c
    · rw [hbc']
    · exact ht b c (hbc.nb hbc') (h0 a ha b hb (hab.nb fun h => hb (h ▸ ha)))
        (h0 a ha c hc (hac.nb fun h => hc (h ▸ ha)))
  obtain ⟨g, hg⟩ := exists_grad f (by
    intro a b c hab hbc hac
    by_cases ha : a ∈ hull w <;> by_cases hb : b ∈ hull w <;> by_cases hc : c ∈ hull w
    · simp [f, ha, hb, hc]
    · by_cases h : t c = t y <;> simp [f, ha, hb, hc, h, two]
    · by_cases h : t b = t y <;> simp [f, ha, hb, hc, h, two]
    · have := same a b c ha hb hc hab hac hbc
      by_cases h : t c = t y <;> simp [f, ha, hb, hc, this, h, two]
    · by_cases h : t a = t y <;> simp [f, ha, hb, hc, h, two]
    · have := same b a c hb ha hc (nsymm hab) hbc hac
      by_cases h : t c = t y <;> simp [f, ha, hb, hc, this, h, two]
    · have := same c a b hc ha hb (nsymm hac) (nsymm hbc) hab
      by_cases h : t b = t y <;> simp [f, ha, hb, hc, this, h, two]
    · simp [f, ha, hb, hc])
  have zero : ∀ u v : ZMod 2, 0 = u + v → u = v := by decide
  have h1 : g x = g x' := (hull_isConn hw hx hx').eq_of g fun u v hu hv huv =>
    zero _ _ (by rw [← hg u v huv.nb']; simp [f, hu, hv])
  have h2 : g y = g y' := (compl_hull_conn hd hf hy hy').eq_of g fun u v hu hv huv => by
    have hu' : u ∉ hull w := hu
    have hv' : v ∉ hull w := hv
    exact zero _ _ (by rw [← hg u v huv.nb']; simp [f, hu', hv'])
  have h3 : f x' y' = f x y := by rw [hg _ _ hxy.nb', hg _ _ hxy'.nb', h1, h2]
  have h4 : f x y = 1 := by simp [f, hx, hy]
  rw [h4] at h3
  by_contra hne
  have h5 : f x' y' = 0 := by simp [f, hx', hy', Ne.symm hne]
  rw [h5] at h3
  exact absurd h3 (by decide)

/-! ## Components -/

/-- A component lies in the set. -/
theorem IsComp.sub {Z w : Set (Site d)} (h : IsComp Z w) : w ⊆ Z := by
  obtain ⟨b, _, rfl⟩ := h
  exact fun z hz => Conn.right hz

/-- A component is connected and not empty. -/
theorem IsComp.isConn {Z w : Set (Site d)} (h : IsComp Z w) : IsConn w := by
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨⟨b, Conn.refl hb⟩, fun x hx y hy => (Conn.in_comp hx).symm.trans (Conn.in_comp hy)⟩

/-- A component contains with a block its neighbors in the set. -/
theorem IsComp.nb {Z w : Set (Site d)} (h : IsComp Z w) {x y : Site d} (hx : x ∈ w) (hy : y ∈ Z)
    (hxy : Nb x y) : y ∈ w := by
  obtain ⟨b, _, rfl⟩ := h
  exact Conn.step hx hxy hy

/-- A component is the set of all blocks that are connected with one of its blocks. -/
theorem IsComp.eq {Z w : Set (Site d)} (h : IsComp Z w) {x : Site d} (hx : x ∈ w) :
    w = {y | Conn Z x y} := by
  obtain ⟨b, _, rfl⟩ := h
  ext y
  exact ⟨fun hy => (Conn.symm hx).trans hy, fun hy => Conn.trans hx hy⟩

/-- Two components are equal or disjoint. -/
theorem IsComp.eq_or_disjoint {Z w v : Set (Site d)} (hw : IsComp Z w) (hv : IsComp Z v) :
    w = v ∨ Disjoint w v := by
  by_cases h : ∃ x, x ∈ w ∧ x ∈ v
  · obtain ⟨x, h1, h2⟩ := h
    exact Or.inl ((hw.eq h1).trans (hv.eq h2).symm)
  · push Not at h
    exact Or.inr (disjoint_left.2 h)

/-- The hulls of two components are nested if they have a common block. -/
theorem IsComp.hull_nested {Z w v : Set (Site d)} (hw : IsComp Z w) (hv : IsComp Z v) {x : Site d}
    (hxw : x ∈ hull w) (hxv : x ∈ hull v) : hull w ⊆ hull v ∨ hull v ⊆ hull w := by
  rcases hw.eq_or_disjoint hv with rfl | h
  · exact Or.inl subset_rfl
  · exact VdW.hull_nested hw.isConn hv.isConn h hxw hxv

/-- A block outside of the hull of a component that has a neighbor in this hull does not lie in the set. -/
theorem IsComp.not_mem_of_nb {Z w : Set (Site d)} (hw : IsComp Z w) {x y : Site d} (hx : x ∈ hull w)
    (hy : y ∉ hull w) (h : Nb x y) : y ∉ Z := fun hyZ =>
  hy (sub_hull w (hw.nb (mem_of_nb_hull hx hy h) hyZ h))

/-- If a component has a block in the hull of another component, it lies in this hull. -/
theorem IsComp.sub_hull_of_mem {Z w v : Set (Site d)} (hw : IsComp Z w) (hv : IsComp Z v) {x : Site d}
    (hx : x ∈ v) (hxw : x ∈ hull w) : v ⊆ hull w := by
  rcases hw.eq_or_disjoint hv with rfl | h
  · exact sub_hull w
  · exact VdW.sub_hull_of_mem hv.isConn.2 h.subset_compl_left hx hxw

/-! ## Largest hidden hulls -/

/-- `w` is a hidden component whose hull lies in no larger hidden hull. -/
def IsTop (Z : Set (Site d)) (S : Set (Set (Site d))) (w : Set (Site d)) : Prop :=
  (IsComp Z w ∧ w.Finite ∧ w ∈ S) ∧
    ∀ v, IsComp Z v → v.Finite → v ∈ S → hull w ⊆ hull v → hull v ⊆ hull w

/-- A largest hidden hull lies in the hidden set. -/
theorem IsTop.sub_hidden {Z : Set (Site d)} {S : Set (Set (Site d))} {w : Set (Site d)}
    (h : IsTop Z S w) : hull w ⊆ hidden Z S := fun _ hb => ⟨w, h.1.1, h.1.2.1, h.1.2.2, hb⟩

/-- Each hidden block lies in a largest hidden hull. -/
theorem exists_top {Z : Set (Site d)} {S : Set (Set (Site d))} {b : Site d}
    (hfin : {w | IsComp Z w ∧ w.Finite ∧ w ∈ S ∧ b ∈ hull w}.Finite) (hb : b ∈ hidden Z S) :
    ∃ w, IsTop Z S w ∧ b ∈ hull w := by
  obtain ⟨w, hw, hmax⟩ := hfin.exists_maximalFor hull _ hb
  exact ⟨w, ⟨⟨hw.1, hw.2.1, hw.2.2.1⟩, fun v h1 h2 h3 h4 => hmax ⟨h1, h2, h3, h4 hw.2.2.2⟩ h4⟩, hw.2.2.2⟩

/-- Two largest hidden hulls with a common block are equal. -/
theorem IsTop.hull_eq {Z : Set (Site d)} {S : Set (Set (Site d))} {w v : Set (Site d)}
    (hw : IsTop Z S w) (hv : IsTop Z S v) {x : Site d} (hxw : x ∈ hull w) (hxv : x ∈ hull v) :
    hull w = hull v := by
  rcases hw.1.1.hull_nested hv.1.1 hxw hxv with h | h
  · exact h.antisymm (hw.2 v hv.1.1 hv.1.2.1 hv.1.2.2 h)
  · exact (hv.2 w hw.1.1 hw.1.2.1 hw.1.2.2 h).antisymm h

/-- The outer neighbors of a largest hidden hull are not hidden. -/
theorem IsTop.not_hidden {Z : Set (Site d)} {S : Set (Set (Site d))} {w : Set (Site d)}
    (hw : IsTop Z S w) {x y : Site d} (hx : x ∈ hull w) (hy : y ∉ hull w) (h : Nb x y) :
    y ∉ hidden Z S := by
  rintro ⟨v, hv, hvf, hvS, hyv⟩
  have hxw := mem_of_nb_hull hx hy h
  have hyZ := hw.1.1.not_mem_of_nb hx hy h
  have hxv : x ∈ hull v := by
    by_contra hxv
    exact hyZ (hv.sub (mem_of_nb_hull hyv hxv h.symm))
  exact hy (hw.2 v hv hvf hvS (hull_sub_hull (hv.sub_hull_of_mem hw.1.1 hxw hxv)) hyv)

/-- The hull of a finite connected set has an outer neighbor if `2 ≤ d`. -/
theorem exists_outer (hd : 2 ≤ d) {w : Set (Site d)} (hw : IsConn w) (hf : w.Finite) :
    ∃ x y, x ∈ hull w ∧ y ∉ hull w ∧ Nb x y := by
  obtain ⟨p, hp⟩ := hw.1
  have h1 := (hullBound d hd w hw hf).1
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨q, hq⟩ := h1.exists_notMem
  obtain ⟨u, v, h2, h3, h4⟩ := exists_exit (sub_hull w hp) hq
  exact ⟨u, v, h2.right, h4, h3⟩

/-! ## The types of the domains -/

/-- The types of the domains. -/
theorem domainTypes : DomainTypes := by
  classical
  intro d hd t S ht hfin
  set Z : Set (Site d) := {x | t x = 0} with hZ
  have memZ : ∀ x, x ∈ Z ↔ t x = 0 := fun x => Iff.rfl
  have ex : ∀ b, b ∈ hidden Z S → ∃ y w x, IsTop Z S w ∧ b ∈ hull w ∧ x ∈ hull w ∧ y ∉ hull w ∧ Nb x y := by
    intro b hb
    obtain ⟨w, hw, hbw⟩ := exists_top (hfin b) hb
    obtain ⟨x, y, h1, h2, h3⟩ := exists_outer hd hw.1.1.isConn hw.1.2.1
    exact ⟨y, w, x, hw, hbw, h1, h2, h3⟩
  choose! o ho using ex
  -- the label of `o b` is the label of all outer neighbors of each largest hidden hull that contains `b`
  have lab : ∀ b w x y, IsTop Z S w → b ∈ hull w → x ∈ hull w → y ∉ hull w → Nb x y →
      t (o b) = t y := by
    intro b w x y hw hb hx hy hxy
    obtain ⟨v, x', hv, hbv, hx', hy', hxy'⟩ := ho b (hw.sub_hidden hb)
    rw [hv.hull_eq hw hbv hb] at hx' hy'
    exact outer_label hd hw.1.1.isConn hw.1.2.1 t ht
      (fun p hp q hq hpq => hw.1.1.not_mem_of_nb hp hq hpq) hx' hy' hxy' hx hy hxy
  refine ⟨?_, ?_, fun b => if b ∈ hidden Z S then t (o b) else t b, ?_, ?_, ?_, ?_⟩
  · rintro w hw ⟨x, hxw, v, hv, hvf, hvS, hxv⟩ y hy
    exact ⟨v, hv, hvf, hvS, hv.sub_hull_of_mem hw hxw hxv hy⟩
  · rintro b b' ⟨hbZ, hb⟩ hbb' ⟨v, hv, hvf, hvS, hbv⟩
    exact hv.not_mem_of_nb hbv (fun h => hb ⟨v, hv, hvf, hvS, h⟩) hbb'.symm hbZ
  · intro b hb
    by_cases hbh : b ∈ hidden Z S
    · obtain ⟨w, x, hw, hbw, hx, hy, hxy⟩ := ho b hbh
      simp only [if_pos hbh]
      exact hw.1.1.not_mem_of_nb hx hy hxy
    · simp only [if_neg hbh]
      exact fun h => hb ⟨h, hbh⟩
  · intro b _ hbh
    simp only [if_neg hbh]
  · intro b b' hb hb' hbb'
    have cross : ∀ p q, p ∈ hidden Z S → q ∉ hidden Z S → Nb p q → t (o p) = t q := by
      intro p q hp hq hpq
      obtain ⟨w, hw, hpw⟩ := exists_top (hfin p) hp
      exact lab p w p q hw hpw hpw (fun h => hq (hw.sub_hidden h)) hpq
    by_cases h : b ∈ hidden Z S <;> by_cases h' : b' ∈ hidden Z S
    · simp only [if_pos h, if_pos h']
      obtain ⟨w, x, hw, hbw, hx, hy, hxy⟩ := ho b' h'
      obtain ⟨v, hv, hbv⟩ := exists_top (hfin b) h
      have hb'v : b' ∈ hull v := by
        by_contra hcon
        exact hv.not_hidden hbv hcon hbb' h'
      rw [hw.hull_eq hv hbw hb'v] at hx hy
      exact lab b v x (o b') hv hbv hx hy hxy
    · simp only [if_pos h, if_neg h']
      exact cross b b' h h' hbb'
    · simp only [if_neg h, if_pos h']
      exact (cross b' b h' h hbb'.symm).symm
    · simp only [if_neg h, if_neg h']
      exact ht b b' hbb' (fun h1 => hb ⟨h1, h⟩) (fun h1 => hb' ⟨h1, h'⟩)
  · intro b hb
    by_cases hbh : b ∈ hidden Z S
    · obtain ⟨w, x, hw, hbw, hx, hy, hxy⟩ := ho b hbh
      have h1 := hw.1.1.not_mem_of_nb hx hy hxy
      refine ⟨o b, h1, hw.not_hidden hx hy hxy, ?_⟩
      have h2 : hull w ⊆ (Z \ hidden Z S)ᶜ := fun p hp hp' => hp'.2 (hw.sub_hidden hp)
      exact ((hull_isConn hw.1.1.isConn hbw hx).mono h2).step hxy fun h => h1 h.1
    · have h1 : b ∉ Z := fun h => hb ⟨h, hbh⟩
      exact ⟨b, h1, hbh, Conn.refl hb⟩

end VdW
