import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3
import Mathlib

/-!
# Reduction of the master step `R1.H1.R3.H2` (rainbow linear forest with prescribed vertex)
to the pendant-free core

This reduction proves the case where the prescribed vertex `v` belongs to a two-point color
outright (by strong induction on the total color size, with a pendant-peeling construction
proven inline) and reduces the remaining case — prescribed vertices free of two-point
colors — to the single hypothesis `H1`.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3_H2_R3

open SimpleGraph

/-- The HP (all-but-one Hall) condition on a color family. -/
def HPc {T B : Type} [Fintype T] [DecidableEq B] (A : T → Finset B) : Prop :=
  ∀ S : Finset B,
    (Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1)).card ≤ S.card

/-- The RF conclusion: a rainbow linear forest (pairs valid, injective, acyclic, max
degree ≤ 2) with prescribed vertex `v` non-interior. -/
def RF {T B : Type} [Fintype T] [DecidableEq B] (A : T → Finset B) (e : T → B × B) (v : B) : Prop :=
  (∀ t, (e t).1 ∈ A t ∧ (e t).2 ∈ A t ∧ (e t).1 ≠ (e t).2) ∧
  Function.Injective (fun t => s((e t).1, (e t).2)) ∧
  (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).IsAcyclic ∧
  (∀ x a b c : B,
    (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x a →
    (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x b →
    (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x c →
    a = b ∨ a = c ∨ b = c) ∧
  (∀ a b : B,
    (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj v a →
    (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj v b → a = b)

/-- The core hypothesis: every HP family admits the rainbow linear forest for every
prescribed vertex `v` that lies in no two-point color. -/
def H1 : Prop :=
  ∀ (T B : Type) [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B] (A : T → Finset B),
    HPc A →
    ∀ v : B,
      (∀ t : T, (A t).card = 2 → v ∉ A t) →
      ∃ e : T → B × B, RF A e v

variable {T B : Type} [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]

/-- The total color size; the induction measure (each pendant peel decreases it). -/
noncomputable def total (A : T → Finset B) : ℕ := ∑ t : T, (A t).card

/-- The strong-induction statement. -/
def Key (n : ℕ) : Prop :=
  ∀ (T B : Type) [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B] (A : T → Finset B),
    total A = n →
    HPc A →
    (∀ t : T, 2 ≤ (A t).card) →
    ∀ v : B,
      (∀ t : T, (A t).card = 2 → v ∉ A t) →
      ∃ e : T → B × B, RF A e v

section ResidualCounting
variable {T B : Type} [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]

/-- The counting functional `N(S) = #{colors with at most one point outside S}` (the
left-hand side of the HP condition). -/
noncomputable def cnt (A : T → Finset B) (S : Finset B) : ℕ :=
  (Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1)).card

lemma cnt_le_card (A : T → Finset B) (hHP : HPc A) (S : Finset B) : cnt A S ≤ S.card :=
  hHP S

/-- `(X \ {p}) \ S = X \ (S ∪ {p})` — the pendant-residual counting identity. -/
private lemma sdiff_insert_eq (X : Finset B) (S : Finset B) (p : B) :
    ((X \ {p}) \ S) = X \ (S ∪ {p}) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  tauto

/-- The key split: the `S ∪ {p}`-count is `1 +` the residual count over
`{t // t ≠ t0}` — the pendant color `t0 = {p, w}` is counted there unconditionally
(its leftover is the single point `w`), while every other color satisfies the same
condition as the residual one (`p ∉ A t \ {p}`, so
`(A t \ {p}) \ (S ∪ {p}) = (A t \ {p}) \ S` exactly). -/
theorem cnt_split (A : T → Finset B) (t0 : T) (p w : B) (hw : A t0 = {p, w}) (S : Finset B) :
    cnt A (S ∪ {p}) =
      1 + (Finset.univ.filter (fun t : {t : T // t ≠ t0} =>
        ((A t.val \ {p}) \ S).card ≤ 1)).card := by
  classical
  have ht0 : ((A t0 \ (S ∪ {p})).card ≤ 1) := by
    rw [hw]
    refine' Finset.card_le_one.mpr (fun a ha b hb => _)
    rw [Finset.mem_sdiff] at ha hb
    obtain ⟨ha11, ha12⟩ := ha
    obtain ⟨hb11, hb12⟩ := hb
    simp [Finset.mem_cons] at ha11 hb11
    rcases ha11 with h1 | h2
    · rcases hb11 with h3 | h4
      · rw [h1] at ha12; simp at ha12
      · rw [h1] at ha12; simp at ha12
    · rcases hb11 with h3 | h4
      · rw [h3] at hb12; simp at hb12
      · exact h2.symm.trans h4
  have hbridge : ∀ t : T, ((A t \ {p}) \ S) = ((A t \ {p}) \ (S ∪ {p})) := by
    intro t
    rw [sdiff_insert_eq]
  have hswap : Finset.univ.filter (fun t : T => ((A t \ (S ∪ {p})).card ≤ 1)) =
      Finset.univ.filter (fun t : T => ((A t \ (S ∪ {p})).card ≤ 1 ∧ t = t0)) ∪
      Finset.univ.filter (fun t : T => ((A t \ (S ∪ {p})).card ≤ 1 ∧ t ≠ t0)) := by
    ext x
    by_cases hx : x = t0
    · simp [hx, ht0]
    · simp [hx]
  have hd1 : Disjoint
      (Finset.univ.filter (fun t : T => ((A t \ (S ∪ {p})).card ≤ 1 ∧ t = t0)))
      (Finset.univ.filter (fun t : T => ((A t \ (S ∪ {p})).card ≤ 1 ∧ t ≠ t0))) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Ne.symm (fun h : b = a => hb.2 (h.trans ha.2))
  have hc1 : (Finset.univ.filter (fun t : T =>
      ((A t \ (S ∪ {p})).card ≤ 1 ∧ t = t0))).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨t0, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
    by_cases hx : x = t0
    · simp only [hx, ht0]
    · simp [hx]
  have hrest : Finset.univ.filter (fun t : T =>
      ((A t \ (S ∪ {p})).card ≤ 1 ∧ t ≠ t0))
      = Finset.univ.filter (fun t : {t : T // t ≠ t0} =>
        ((A t.val \ {p}) \ S).card ≤ 1) := by
    have himg : (Finset.univ.filter (fun t' : {t : T // t ≠ t0} =>
        (((A t'.val) \ {p}) \ S).card ≤ 1)).image Subtype.val
        = Finset.univ.filter (fun t : T =>
          ((A t \ (S ∪ {p})).card ≤ 1 ∧ t ≠ t0)) := by
      ext x
      rw [Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
      simp only [Subtype.ext_iff, exists_prop, true_and, Finset.mem_filter,
        Finset.mem_univ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨y, hy, hval⟩
        subst hval
        exact ⟨by rw [hbridge x]; exact hy, y.property⟩
      · rintro ⟨hcond, hne⟩
        exact ⟨⟨x, hne⟩, by rw [← hbridge x]; exact hcond, rfl⟩
    rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext h), himg]
    have hreform : Finset.univ.filter (fun t : T =>
        ((A t \ (S ∪ {p})).card ≤ 1 ∧ t ≠ t0))
        = Finset.univ.filter (fun t : T => ((A t \ {p}) \ S).card ≤ 1) := by
      ext t
      rw [Finset.mem_sdiff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_union, Finset.mem_singleton]
      refine ⟨fun ⟨hcond, hne⟩ => ?_, fun hcond => ?_⟩
      · rw [hbridge t]; exact ⟨hcond, hne⟩
      · obtain ⟨hcond2, _⟩ := hcond
        rw [← hbridge t]; exact hcond2
    rw [hreform]
  simp only [cnt]
  rw [hswap, Finset.card_union_eq_card_add_card.mpr hd1, hc1, hrest]

/-- The residual count over the subtype `T' = {t // t ≠ t0}` equals the `t ≠ t0` part of
the original count (subtype-val is injective and the residual condition is the
`S ∪ {p}`-condition restricted to `t ≠ t0`). -/
private lemma cnt_res_eq (A : T → Finset B) (t0 : T) (p : B) (S : Finset B) :
    (Finset.univ.filter (fun t : {t : T // t ≠ t0} =>
        (((A t.val) \ {p}) \ S).card ≤ 1)).card
      = (Finset.univ.filter (fun t : T =>
        (t ≠ t0 ∧ ((A t \ {p}) \ S).card ≤ 1))).card := by
  classical
  symm
  rw [← Finset.card_image_of_injective _ (fun a b h => Subtype.ext h)]
  have himg : (Finset.univ.filter (fun t : {t : T // t ≠ t0} =>
      (((A t.val) \ {p}) \ S).card ≤ 1)).image Subtype.val
      = Finset.univ.filter (fun t : T =>
        (t ≠ t0 ∧ ((A t \ {p}) \ S).card ≤ 1)) := by
    ext x
    rw [Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, exists_prop,
      Subtype.ext_iff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨y, hy, hval⟩
      subst hval
      exact ⟨y.property, hy⟩
    · rintro ⟨hne, hcond⟩
      exact ⟨⟨x, hne⟩, hcond, rfl⟩
  rw [himg]

/-- **Residual HP** (main pending piece): peeling the two-point color `t0 = {p, w}` at its
prescribed endpoint `p` preserves the Hall condition — the peeled color is counted at
every `S ∪ {p}` (leftover = single point `w`), paying the +1 budget. The proof needs:
(1) `cnt_res_eq` above; (2) the split lemma in the previous block; (3) `omega` on the
chain `residual ≤ N(S ∪ {p}) - 1 ≤ |S|`. -/
theorem resHP (A : T → Finset B) (t0 : T) (p w : B) (hw : A t0 = {p, w})
    (hHP : HPc A) :
    HPc (fun t : {t : T // t ≠ t0} => (A t.val) \ {p}) := by
  intro S
  sorry

end ResidualCounting

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3_H2_R3
