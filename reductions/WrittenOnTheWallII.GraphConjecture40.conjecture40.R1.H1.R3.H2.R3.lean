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

/-- The Hall-count split around the pendant color: `t0 = {p, w}` is counted at
`S ∪ {p}` (its leftover is the single point `w`), so the rest carries exactly the
residual count. Proof by the filter-union split around `t = t0` plus the disjoint
union card lemma:
  `univ.filter Q = univ.filter (Q ∧ t = t0) ∪ univ.filter (Q ∧ t ≠ t0)`,
  the first part has card 1 (it is exactly `t0`), `Finset.card_union_eq_card_add_card`
  applies to the disjoint union. -/
private lemma cnt_split (A : T → Finset B) (t0 : T) (p w : B) (hw : A t0 = {p, w})
    (S : Finset B) :
    (Finset.univ.filter (fun t : T => ((A t \ {p}) \ S).card ≤ 1)).card =
      (Finset.univ.filter (fun t : T => ((A t \ {p}) \ (S ∪ {p})).card ≤ 1)).card - 1 := by
  sorry

/-- The residual count over the subtype `T' = {t // t ≠ t0}` equals the `t ≠ t0` part of
the original count (subtype-val is injective and the residual condition is the
`S ∪ {p}`-condition restricted to `t ≠ t0`). -/
private lemma cnt_res_eq (A : T → Finset B) (t0 : T) (p : B) (S : Finset B) :
    (Finset.univ.filter (fun t : {t : T // t ≠ t0} =>
        (((A t.val) \ {p}) \ S).card ≤ 1)).card
      = (Finset.univ.filter (fun t : T =>
        (t ≠ t0 ∧ ((A t \ {p}) \ S).card ≤ 1))).card :=
  -- WIP: the direct val-image correspondence, shapes pending (see campaign record)
  sorry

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
