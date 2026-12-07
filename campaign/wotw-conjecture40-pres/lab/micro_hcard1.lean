import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Basic

example {T : Type} [Fintype T] [DecidableEq T] (Q : T → Prop) [DecidablePred Q]
    (t0 : T) (hQ0 : Q t0) :
    (Finset.univ.filter (fun t : T => Q t ∧ t = t0)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨t0, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
  by_cases hx : x = t0
  · simp [hx, hQ0]
  · simp [hx]
