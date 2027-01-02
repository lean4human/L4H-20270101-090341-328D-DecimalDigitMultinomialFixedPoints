import SevenCarry

namespace DigitCompression

private def doublePotential (c : ℕ) : ℤ :=
  ([0, -38, -2, -18, 4, -36, 2, -14, 12, -26, -12, -36, 16, -28, -30, -32,
    20, -18, -26, -24, -2, -34, -8, -20, 2, -42, -4, -16, 10, -28, 0, -26,
    14, -32, -14, -22, 18, -20, -2, -14, 4, -34, 2, -10, 8, -32, 6, -6, 16]
      : List ℤ)[c]?.getD 0

private theorem double_step (c x : ℕ) (hc : c < 49) (hx : x < 10) :
    (x : ℤ) + ((49*x+c)%10 : ℕ) + doublePotential ((49*x+c)/10) ≤
      13 * (digitGap x + digitGap ((49*x+c)%10) : ℤ) + doublePotential c := by
  have table : ∀ c : Fin 49, ∀ x : Fin 10,
      (x.val : ℤ) + ((49*x.val+c.val)%10 : ℕ) +
        doublePotential ((49*x.val+c.val)/10) ≤
        13 * (digitGap x.val + digitGap ((49*x.val+c.val)%10) : ℤ) +
          doublePotential c.val := by
    decide +kernel
  exact table ⟨c,hc⟩ ⟨x,hx⟩

private theorem double_exit (c : ℕ) (hc : c < 49) :
    (digitScore c : ℤ) + doublePotential 0 ≤
      13 * (gapScore c : ℤ) + doublePotential c := by
  have table : ∀ c : Fin 49,
      (digitScore c.val : ℤ) + doublePotential 0 ≤
        13 * (gapScore c.val : ℤ) + doublePotential c.val := by
    decide +kernel
  exact table ⟨c,hc⟩

theorem fortyNineCarry (a c : ℕ) (hc : c < 49) :
    (digitScore a : ℤ) + digitScore (49*a+c) + doublePotential 0 ≤
      13 * (gapScore a + gapScore (49*a+c) : ℤ) + doublePotential c := by
  induction a using Nat.strong_induction_on generalizing c with
  | h a ih =>
    by_cases ha : a = 0
    · subst a
      simpa [digitScore, gapScore] using double_exit c hc
    · have hab : 49*a+c ≠ 0 := by omega
      have hsmall : a / 10 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      have hx : a%10 < 10 := Nat.mod_lt _ (by decide)
      have hr : (49 * (a%10) + c)/10 < 49 := by omega
      have hh := ih (a/10) hsmall ((49*(a%10)+c)/10) hr
      have hs := double_step c (a%10) hc hx
      have hrem : (49*a+c)%10 = (49*(a%10)+c)%10 := by omega
      have hquot : (49*a+c)/10 = 49*(a/10)+(49*(a%10)+c)/10 := by omega
      unfold digitScore gapScore at *
      rw [Nat.digits_eq_cons_digits_div (by decide) ha,
        Nat.digits_eq_cons_digits_div (by decide) hab, hrem, hquot]
      simp only [List.sum_cons, List.map_cons]
      push_cast at *
      omega

theorem fortyNine_digits (a : ℕ) :
    digitScore a + digitScore (49*a) ≤ 13 * (gapScore a + gapScore (49*a)) := by
  have hh := fortyNineCarry a 0 (by decide)
  simp only [add_zero] at hh
  omega

theorem no_gap_two_large_fiber (a b : ℕ)
    (ha : digitCoefficient a = a) (hb : digitCoefficient b = b)
    (hs : (Nat.digits 10 a).sum = (Nat.digits 10 b).sum)
    (hu : u (Nat.digits 10 a) = u (Nat.digits 10 b))
    (hv : v (Nat.digits 10 a) = v (Nat.digits 10 b))
    (hw : w (Nat.digits 10 a) = w (Nat.digits 10 b))
    (he : e (Nat.digits 10 b) - e (Nat.digits 10 a) = 2) :
    ((Nat.digits 10 b).sum : ℤ) ≤ 13 * u (Nat.digits 10 b) := by
  have hab := coefficient_progression (Nat.digits 10 a) (Nat.digits 10 b)
    (fun _ hx => Nat.digits_lt_base (by decide) hx)
    (fun _ hx => Nat.digits_lt_base (by decide) hx)
    hs hu hv hw 2 he
  change digitCoefficient a = (70 : ℕ)^2 * digitCoefficient b at hab
  rw [ha, hb] at hab
  norm_num at hab
  have hb0 : b ≠ 0 := by
    intro hz
    subst b
    have bad : digitCoefficient 0 = 0 := hb
    revert bad
    decide +kernel
  have hzero := scores_mul_ten (n := 49*b) (by omega)
  have hzero' := scores_mul_ten (n := 10*(49*b)) (by omega)
  have haScore : digitScore a = digitScore (49*b) := by
    rw [hab, show 4900*b = 10*(10*(49*b)) by omega, hzero'.1, hzero.1]
  have haGap : gapScore a = gapScore (49*b) := by
    rw [hab, show 4900*b = 10*(10*(49*b)) by omega, hzero'.2, hzero.2]
  have hc := fortyNine_digits b
  rw [← haScore, ← haGap] at hc
  have hsa : digitScore a = digitScore b := hs
  change (digitScore b : ℤ) ≤ _
  have hga : (gapScore a : ℤ) = u (Nat.digits 10 a) :=
    digitGap_sum _ (fun _ hx => Nat.digits_lt_base (by decide) hx)
  have hgb : (gapScore b : ℤ) = u (Nat.digits 10 b) :=
    digitGap_sum _ (fun _ hx => Nat.digits_lt_base (by decide) hx)
  omega

#print axioms DigitCompression.fortyNine_digits
#print axioms DigitCompression.no_gap_two_large_fiber

end DigitCompression
