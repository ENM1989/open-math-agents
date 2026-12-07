import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Basic

example {T B : Type} [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
    {S : Finset B} {p w : B} (A : T → Finset B) (t0 : T) (hw : A t0 = {p, w}) :
    ((A t0 \ {p}) \ (S ∪ {p})).card ≤ 1 := by
  rw [hw]
  refine' Finset.card_le_one.mpr (fun a ha b hb => _)
  simp only [Finset.mem_sdiff] at ha hb
  rw [Finset.mem_insert] at ha hb
  rcases ha.1 with rfl | a_w
  · -- a = p branch, p substituted by a: ha.2 : ¬(a ∈ S ∪ {a})
    exact absurd (Finset.mem_insert_self a S) ha.2
  · rcases (Finset.mem_singleton.mp ha.1) with (rfl : a = w)
    rcases hb.1 with rfl | b_w
    · -- b = p branch, p substituted by b: hb.2 : ¬(b ∈ S ∪ {b})
      exact absurd (Finset.mem_insert_self b S) hb.2
    · rcases (Finset.mem_singleton.mp hb.1) with (rfl : b = w)
      -- a = w and b = w
      exact Finset.mem_singleton.mp a_w ▸ Finset.mem_singleton.mp b_w