import OMAStatements.S_oeis_a271480

/-! Proof of A271480: Barker's conjectured recurrence (F2) and generating function (F3)
hold for the sequence defined by the conjectured closed form (F1). -/

open PowerSeries

namespace OMA.S_oeis_a271480

/-! ## The numerator -/

/-- Numerator of `a`; note `a k = N k / 96` by definition. -/
def N (k : ℕ) : ℤ :=
  93 + 3 * (-1) ^ k + 88 * (k : ℤ) + 4 * (k : ℤ) ^ 2 + 8 * (k : ℤ) ^ 3 + 2 * (k : ℤ) ^ 4

theorem a_eq (k : ℕ) : a k = N k / 96 := rfl

theorem neg_one_two_mul (m : ℕ) : (-1 : ℤ) ^ (2 * m) = 1 := by
  rw [pow_mul]
  rw [show ((-1 : ℤ) ^ 2 : ℤ) = 1 by norm_num, one_pow]

theorem neg_one_two_mul_add_one (m : ℕ) : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
  rw [pow_succ, neg_one_two_mul]
  norm_num

theorem N_even (m : ℕ) : N (2 * m) = 32 * m ^ 4 + 64 * m ^ 3 + 16 * m ^ 2 + 176 * m + 96 := by
  simp only [N, neg_one_two_mul]
  push_cast
  ring

theorem N_odd (m : ℕ) : N (2 * m + 1) =
    32 * m ^ 4 + 128 * m ^ 3 + 160 * m ^ 2 + 256 * m + 192 := by
  simp only [N, neg_one_two_mul_add_one]
  push_cast
  ring

/-! ## Exact divisibility by 96 -/

theorem dvd_Ne (m : ℤ) : 96 ∣ (32 * m ^ 4 + 64 * m ^ 3 + 16 * m ^ 2 + 176 * m + 96 : ℤ) := by
  have key : ∀ x : ZMod 96,
      (32 * x ^ 4 + 64 * x ^ 3 + 16 * x ^ 2 + 176 * x + 96 : ZMod 96) = 0 := by
    decide
  have hz0 : ((32 * m ^ 4 + 64 * m ^ 3 + 16 * m ^ 2 + 176 * m + 96 : ℤ) : ZMod 96) = 0 := by
    simpa only [Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_ofNat] using key (m : ZMod 96)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 96).mp hz0

theorem dvd_No (m : ℤ) : 96 ∣ (32 * m ^ 4 + 128 * m ^ 3 + 160 * m ^ 2 + 256 * m + 192 : ℤ) := by
  have key : ∀ x : ZMod 96,
      (32 * x ^ 4 + 128 * x ^ 3 + 160 * x ^ 2 + 256 * x + 192 : ZMod 96) = 0 := by
    decide
  have hz0 : ((32 * m ^ 4 + 128 * m ^ 3 + 160 * m ^ 2 + 256 * m + 192 : ℤ) : ZMod 96) = 0 := by
    simpa only [Int.cast_pow, Int.cast_mul, Int.cast_add, Int.cast_ofNat] using key (m : ZMod 96)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 96).mp hz0

theorem dvd_N (k : ℕ) : 96 ∣ N k := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [N_even]
    exact dvd_Ne (m : ℤ)
  · rw [N_odd]
    exact dvd_No (m : ℤ)

theorem N_mul (k : ℕ) : 96 * a k = N k := by
  have h := Int.ediv_mul_cancel (dvd_N k)
  rw [a_eq k, show (96 : ℤ) * (N k / 96) = N k / 96 * 96 by ring]
  exact h

/-! ## The recurrence -/

theorem recurrence (n : ℕ) (hn : 5 < n) :
    a n = 4 * a (n - 1) - 5 * a (n - 2) + 5 * a (n - 4) - 4 * a (n - 5) + a (n - 6) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · -- n = 2 * m, so m ≥ 3
    have h3 : 3 ≤ m := by omega
    have e1 : (2 * m - 1 : ℕ) = 2 * (m - 1) + 1 := by omega
    have e2 : (2 * m - 2 : ℕ) = 2 * (m - 1) := by omega
    have e4 : (2 * m - 4 : ℕ) = 2 * (m - 2) := by omega
    have e5 : (2 * m - 5 : ℕ) = 2 * (m - 3) + 1 := by omega
    have e6 : (2 * m - 6 : ℕ) = 2 * (m - 3) := by omega
    simp only [e1, e2, e4, e5, e6]
    refine mul_left_cancel₀ (a := (96 : ℤ)) (by norm_num) ?_
    have hA : ∀ k : ℕ, 96 * a k = N k := N_mul
    rw [hA (2 * m), N_even]
    have hR : 96 * (4 * a (2 * (m - 1) + 1) - 5 * a (2 * (m - 1)) + 5 * a (2 * (m - 2)) -
        4 * a (2 * (m - 3) + 1) + a (2 * (m - 3))) =
        4 * (96 * a (2 * (m - 1) + 1)) - 5 * (96 * a (2 * (m - 1))) +
          5 * (96 * a (2 * (m - 2))) - 4 * (96 * a (2 * (m - 3) + 1)) + 96 * a (2 * (m - 3)) := by
      ring
    rw [hR, hA (2 * (m - 1) + 1), N_odd, hA (2 * (m - 1)), N_even, hA (2 * (m - 2)), N_even,
      hA (2 * (m - 3) + 1), N_odd, hA (2 * (m - 3)), N_even]
    have c1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have c2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    have c3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega
    simp only [c1, c2, c3]
    push_cast
    ring
  · -- n = 2 * m + 1, so m ≥ 3
    have h3 : 3 ≤ m := by omega
    have e1 : (2 * m + 1 - 1 : ℕ) = 2 * m := by omega
    have e2 : (2 * m + 1 - 2 : ℕ) = 2 * (m - 1) + 1 := by omega
    have e4 : (2 * m + 1 - 4 : ℕ) = 2 * (m - 2) + 1 := by omega
    have e5 : (2 * m + 1 - 5 : ℕ) = 2 * (m - 2) := by omega
    have e6 : (2 * m + 1 - 6 : ℕ) = 2 * (m - 3) + 1 := by omega
    simp only [e1, e2, e4, e5, e6]
    refine mul_left_cancel₀ (a := (96 : ℤ)) (by norm_num) ?_
    have hA : ∀ k : ℕ, 96 * a k = N k := N_mul
    rw [hA (2 * m + 1), N_odd]
    have hR : 96 * (4 * a (2 * m) - 5 * a (2 * (m - 1) + 1) + 5 * a (2 * (m - 2) + 1) -
        4 * a (2 * (m - 2)) + a (2 * (m - 3) + 1)) =
        4 * (96 * a (2 * m)) - 5 * (96 * a (2 * (m - 1) + 1)) + 5 * (96 * a (2 * (m - 2) + 1)) -
          4 * (96 * a (2 * (m - 2))) + 96 * a (2 * (m - 3) + 1) := by
      ring
    rw [hR, hA (2 * m), N_even, hA (2 * (m - 1) + 1), N_odd, hA (2 * (m - 2) + 1), N_odd,
      hA (2 * (m - 2)), N_even, hA (2 * (m - 3) + 1), N_odd]
    have c1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    have c2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
    have c3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega
    simp only [c1, c2, c3]
    push_cast
    ring

/-! ## The generating function -/

/-- Coefficient table of `(1 - X)^5 * (1 + X) = 1 - 4X + 5X^2 - 5X^4 + 4X^5 - X^6`. -/
def df : ℕ → ℤ := fun j =>
  (if j = 0 then 1 else 0) - 4 * (if j = 1 then 1 else 0) + 5 * (if j = 2 then 1 else 0) -
    5 * (if j = 4 then 1 else 0) + 4 * (if j = 5 then 1 else 0) - (if j = 6 then 1 else 0)

/-- RHS coefficient table of `1 - 2X + X^2 + 2X^3 - X^4`. -/
def rf : ℕ → ℤ := fun j =>
  (if j = 0 then 1 else 0) - 2 * (if j = 1 then 1 else 0) + (if j = 2 then 1 else 0) +
    2 * (if j = 3 then 1 else 0) - (if j = 4 then 1 else 0)

theorem nC1 : (1 : PowerSeries ℤ) = C (1 : ℤ) := by norm_num
theorem n4x (x : PowerSeries ℤ) : (4 : PowerSeries ℤ) * x = C (4 : ℤ) * x := by norm_num
theorem n5x (x : PowerSeries ℤ) : (5 : PowerSeries ℤ) * x = C (5 : ℤ) * x := by norm_num
theorem n2x (x : PowerSeries ℤ) : (2 : PowerSeries ℤ) * x = C (2 : ℤ) * x := by norm_num

theorem coeffCmul (n : ℕ) (c : ℤ) (φ : PowerSeries ℤ) : (C c * φ).coeff n = c * φ.coeff n := by
  rw [mul_comm, PowerSeries.coeff_mul_C]
  ring

/-- Coefficient of `mk f * C c` shifted by `X^k`. -/
theorem coeff_mkC_Xpow (n k : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    ((mk f * C c) * X ^ k).coeff n = if k ≤ n then f (n - k) * c else 0 := by
  rw [PowerSeries.coeff_mul_X_pow']
  split_ifs with hk
  · rw [PowerSeries.coeff_mul_C]
    simp only [PowerSeries.coeff_mk]
  · rfl

/-- `mk df` as an explicit C·X^k sum (numeral-free, robust). -/
theorem mk_df_eq : mk df =
    C 1 - C 4 * X + C 5 * X ^ 2 - C 5 * X ^ 4 + C 4 * X ^ 5 - C 1 * X ^ 6 := by
  refine PowerSeries.ext (fun j => ?_)
  simp only [PowerSeries.coeff_mk, map_add, map_sub, map_neg, coeffCmul,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_C, PowerSeries.coeff_X]
  rcases Nat.lt_or_ge j 7 with hj | hj
  · interval_cases j <;> (simp [df] <;> try norm_num)
  · simp only [df, if_neg (by omega : ¬ (j = 0)), if_neg (by omega : ¬ (j = 1)),
      if_neg (by omega : ¬ (j = 2)), if_neg (by omega : ¬ (j = 4)),
      if_neg (by omega : ¬ (j = 5)), if_neg (by omega : ¬ (j = 6))]
    ring

/-- Numerator polynomial equals the explicit C-form (bridge test). -/
theorem poly_bridge : ((1 - X) ^ 5 * (1 + X) : PowerSeries ℤ) =
    C 1 - C 4 * X + C 5 * X ^ 2 - C 5 * X ^ 4 + C 4 * X ^ 5 - C 1 * X ^ 6 := by
  have h1 : ((1 - X) ^ 5 * (1 + X) : PowerSeries ℤ) =
      1 - 4 * X + 5 * X ^ 2 - 5 * X ^ 4 + 4 * X ^ 5 - X ^ 6 := by
    ring
  rw [h1, nC1, n4x, n5x, n5x, n4x]
  rw [← nC1, one_mul]

theorem R_expansion :
    ((1 - 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 : PowerSeries ℤ)) = mk rf := by
  refine PowerSeries.ext (fun j => ?_)
  simp only [nC1, n2x, map_add, map_sub, coeffCmul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_C, PowerSeries.coeff_mk, PowerSeries.coeff_X, rf]

theorem solution_gf :
    mk a * ((1 - X) ^ 5 * (1 + X)) = ((1 - 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 : PowerSeries ℤ)) := by
  refine PowerSeries.ext (fun n => ?_)
  have hD : mk a * ((1 - X) ^ 5 * (1 + X)) = mk a * mk df := by
    rw [poly_bridge, mk_df_eq]
  rw [hD, R_expansion]
  have h1 : mk a * mk df =
      (mk a * C 1) * X ^ 0 - (mk a * C 4) * X ^ 1 + (mk a * C 5) * X ^ 2 -
        (mk a * C 5) * X ^ 4 + (mk a * C 4) * X ^ 5 - (mk a * C 1) * X ^ 6 := by
    rw [mk_df_eq]
    ring
  rw [h1]
  simp only [map_add, map_sub, coeff_mkC_Xpow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> (simp [rf] <;> try norm_num [a_eq, N])
  · rw [if_pos (show (0:ℕ) ≤ n by omega), if_pos (show (1:ℕ) ≤ n by omega),
        if_pos (show (2:ℕ) ≤ n by omega), if_pos (show (4:ℕ) ≤ n by omega),
        if_pos (show (5:ℕ) ≤ n by omega), if_pos (show (6:ℕ) ≤ n by omega)]
    simp only [Nat.sub_zero]
    simp only [rf, if_neg (by omega : ¬ (n = 0)), if_neg (by omega : ¬ (n = 1)),
      if_neg (by omega : ¬ (n = 2)), if_neg (by omega : ¬ (n = 3)),
      if_neg (by omega : ¬ (n = 4))]
    rw [recurrence n (by omega : 5 < n)]
    push_cast
    ring

end OMA.S_oeis_a271480

theorem OMA.solution : type_of% @OMA.S_oeis_a271480.main :=
  ⟨OMA.S_oeis_a271480.recurrence, OMA.S_oeis_a271480.solution_gf⟩
