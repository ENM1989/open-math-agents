import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Basic

example {T : Type} [Fintype T] [DecidableEq T] (Q : T → Prop) [DecidablePred Q]
    (t0 : T) (hQ0 : Q t0) :
    Disjoint (Finset.univ.filter (fun t : T => Q t ∧ t = t0))
      (Finset.univ.filter (fun t : T => Q t ∧ t ≠ t0)) := by
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact Ne.symm (fun h : b = a => hb.2 (h.trans ha.2))
