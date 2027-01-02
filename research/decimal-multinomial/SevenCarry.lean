import DigitCompression

namespace DigitCompression

def digitGap (d : ℕ) : ℕ := u [d] |>.toNat

def carryPotential (c : ℕ) : ℕ := [32, 20, 20, 0, 36, 4, 8][c]?.getD 0

theorem nonnegative_digitGap (d : ℕ) (hd : d < 10) :
    (digitGap d : ℤ) = u [d] := by
  apply Int.toNat_of_nonneg
  exact (digit_bounds [d] (by simpa using hd)).1

theorem digitGap_sum (digits : List ℕ) (decimals : ∀ d ∈ digits, d < 10) :
    ((digits.map digitGap).sum : ℤ) = u digits := by
  induction digits with
  | nil => decide +kernel
  | cons d ds ih =>
    have h₁ := nonnegative_digitGap d (decimals _ List.mem_cons_self)
    have h₂ := ih (fun _ hx => decimals _ (List.mem_cons_of_mem _ hx))
    simp only [u, List.map_cons, List.sum_cons, Nat.cast_add, val_cons, List.sum_nil] at h₁ h₂ ⊢
    simp [val, denom] at h₁
    omega

theorem carry_step (c x : ℕ) (hc : c < 7) (hx : x < 10) :
    x + (7*x+c)%10 + carryPotential ((7*x+c)/10) ≤
      7 * (digitGap x + digitGap ((7*x+c)%10)) + carryPotential c := by
  have table : ∀ c : Fin 7, ∀ x : Fin 10,
      x.val + (7*x.val+c.val)%10 + carryPotential ((7*x.val+c.val)/10) ≤
        7 * (digitGap x.val + digitGap ((7*x.val+c.val)%10)) + carryPotential c.val := by
    decide +kernel
  exact table ⟨c,hc⟩ ⟨x,hx⟩

theorem carry_exit (c : ℕ) (hc : c < 7) :
    c + carryPotential 0 ≤ 7 * digitGap c + carryPotential c := by
  have table : ∀ c : Fin 7,
      c.val + carryPotential 0 ≤ 7 * digitGap c.val + carryPotential c.val := by
    decide +kernel
  exact table ⟨c,hc⟩

def digitScore (n : ℕ) : ℕ := (Nat.digits 10 n).sum

def gapScore (n : ℕ) : ℕ := ((Nat.digits 10 n).map digitGap).sum

theorem sevenCarry (a c : ℕ) (hc : c < 7) :
    digitScore a + digitScore (7*a+c) + carryPotential 0 ≤
      7 * (gapScore a + gapScore (7*a+c)) + carryPotential c := by
  induction a using Nat.strong_induction_on generalizing c with
  | h a ih =>
    by_cases ha : a = 0
    · subst a
      by_cases hz : c = 0
      · subst c
        simp [digitScore, gapScore]
      · simpa [digitScore, gapScore, Nat.digits_of_lt 10 c hz (by omega : c < 10)]
          using carry_exit c hc
    · have hab : 7*a+c ≠ 0 := by omega
      have hsmall : a / 10 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      have hx : a%10 < 10 := Nat.mod_lt _ (by decide)
      have hr : (7 * (a%10) + c)/10 < 7 := by omega
      have hh := ih (a/10) hsmall ((7*(a%10)+c)/10) hr
      have hs := carry_step c (a%10) hc hx
      have hrem : (7*a+c)%10 = (7*(a%10)+c)%10 := by omega
      have hquot : (7*a+c)/10 = 7*(a/10)+(7*(a%10)+c)/10 := by omega
      unfold digitScore gapScore at *
      rw [Nat.digits_eq_cons_digits_div (by decide) ha,
        Nat.digits_eq_cons_digits_div (by decide) hab, hrem, hquot]
      simp only [List.sum_cons, List.map_cons]
      omega

theorem seven_digits (a : ℕ) :
    digitScore a + digitScore (7*a) ≤ 7 * (gapScore a + gapScore (7*a)) := by
  simpa only [add_zero, Nat.add_le_add_iff_right] using sevenCarry a 0 (by decide)

theorem scores_mul_ten {n : ℕ} (hn : n ≠ 0) :
    digitScore (10*n) = digitScore n ∧ gapScore (10*n) = gapScore n := by
  have hmul : 10*n ≠ 0 := by omega
  have hd : Nat.digits 10 (10*n) = 0 :: Nat.digits 10 n := by
    rw [Nat.digits_eq_cons_digits_div (by decide) hmul]
    have hm : (10*n)%10 = 0 := by omega
    have hq : (10*n)/10 = n := by omega
    rw [hm,hq]
  have hz : digitGap 0 = 0 := by decide +kernel
  simp only [digitScore, gapScore, hd, List.map_cons, List.sum_cons, hz, zero_add, and_self]

theorem no_adjacent_large_fiber (a b : ℕ)
    (ha : digitCoefficient a = a) (hb : digitCoefficient b = b)
    (hs : (Nat.digits 10 a).sum = (Nat.digits 10 b).sum)
    (hu : u (Nat.digits 10 a) = u (Nat.digits 10 b))
    (hv : v (Nat.digits 10 a) = v (Nat.digits 10 b))
    (hw : w (Nat.digits 10 a) = w (Nat.digits 10 b))
    (he : e (Nat.digits 10 b) - e (Nat.digits 10 a) = 1) :
    ((Nat.digits 10 b).sum : ℤ) ≤ 7 * u (Nat.digits 10 b) := by
  have hab := coefficient_progression (Nat.digits 10 a) (Nat.digits 10 b)
    (fun _ hx => Nat.digits_lt_base (by decide) hx)
    (fun _ hx => Nat.digits_lt_base (by decide) hx)
    hs hu hv hw 1 he
  change digitCoefficient a = (70 : ℕ)^1 * digitCoefficient b at hab
  rw [ha, hb, pow_one] at hab
  have hb0 : b ≠ 0 := by
    intro hz
    subst b
    have bad : digitCoefficient 0 = 0 := hb
    revert bad
    decide +kernel
  have hzero := scores_mul_ten (n := 7*b) (by omega)
  have haScore : digitScore a = digitScore (7*b) := by
    rw [hab, show 70*b = 10*(7*b) by omega, hzero.1]
  have haGap : gapScore a = gapScore (7*b) := by
    rw [hab, show 70*b = 10*(7*b) by omega, hzero.2]
  have hc := seven_digits b
  rw [← haScore, ← haGap] at hc
  have hsa : digitScore a = digitScore b := hs
  change (digitScore b : ℤ) ≤ _
  have hga : (gapScore a : ℤ) = u (Nat.digits 10 a) :=
    digitGap_sum _ (fun _ hx => Nat.digits_lt_base (by decide) hx)
  have hgb : (gapScore b : ℤ) = u (Nat.digits 10 b) :=
    digitGap_sum _ (fun _ hx => Nat.digits_lt_base (by decide) hx)
  omega

#print axioms DigitCompression.seven_digits
#print axioms DigitCompression.no_adjacent_large_fiber

end DigitCompression
