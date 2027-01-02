import Target
import Mathlib

namespace DigitCompression

def denom (digits : List ℕ) : ℕ := (digits.map Nat.factorial).prod

def val (digits : List ℕ) (p : ℕ) : ℤ := (denom digits).factorization p

def u (digits : List ℕ) : ℤ := 3 * (digits.sum : ℤ) - 4 * (val digits 2 - val digits 5)

def v (digits : List ℕ) : ℤ := (digits.sum : ℤ) - 4 * val digits 3

def w (digits : List ℕ) : ℤ := val digits 5 - val digits 7

def e (digits : List ℕ) : ℤ := val digits 5

theorem denom_pos (digits : List ℕ) : 0 < denom digits := by
  induction digits with
  | nil => decide
  | cons d ds ih =>
    simpa only [denom, List.map_cons, List.prod_cons] using Nat.mul_pos (Nat.factorial_pos d) ih

theorem val_cons (d : ℕ) (ds : List ℕ) (p : ℕ) :
    val (d :: ds) p = (d.factorial.factorization p : ℤ) + val ds p := by
  change ((d.factorial * denom ds).factorization p : ℤ) =
    (d.factorial.factorization p : ℤ) + (denom ds).factorization p
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (denom_pos ds).ne',
    Finsupp.add_apply, Nat.cast_add]

theorem digit_bounds (digits : List ℕ) (decimals : ∀ d ∈ digits, d < 10) :
    0 ≤ u digits ∧ -(7 * u digits) ≤ 3 * v digits ∧ v digits ≤ u digits ∧
      0 ≤ w digits ∧ 6 * w digits ≤ u digits := by
  have table : ∀ d : Fin 10,
      0 ≤ u [d.val] ∧ -(7 * u [d.val]) ≤ 3 * v [d.val] ∧
        v [d.val] ≤ u [d.val] ∧ 0 ≤ w [d.val] ∧ 6 * w [d.val] ≤ u [d.val] := by
    decide +kernel
  induction digits with
  | nil => decide +kernel
  | cons d ds ih =>
    have h₁ := table ⟨d, decimals _ List.mem_cons_self⟩
    have h₂ := ih (fun x hx => decimals x (List.mem_cons_of_mem _ hx))
    simp only [u, v, w, List.sum_cons, Nat.cast_add, val_cons, List.sum_nil] at h₁ h₂ ⊢
    simp [val, denom] at h₁
    omega

theorem quotient_mul (digits : List ℕ) : digits.multinomial * denom digits = digits.sum.factorial := by
  induction digits with
  | nil => decide
  | cons d ds ih =>
    simp only [List.multinomial_cons, denom, List.map_cons, List.prod_cons, List.sum_cons]
    change (Nat.choose (d + ds.sum) d * ds.multinomial) * (d.factorial * denom ds) = _
    calc
      _ = Nat.choose (d + ds.sum) d * d.factorial * (ds.multinomial * denom ds) := by ring
      _ = _ := by
        rw [ih]
        simpa only [Nat.add_sub_cancel_left] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d ds.sum)

theorem factorization_balance (digits : List ℕ) (p : ℕ) :
    (digits.multinomial.factorization p : ℤ) + val digits p =
      (digits.sum.factorial.factorization p : ℤ) := by
  have hn : digits.multinomial ≠ 0 := by
    intro he
    exact Nat.factorial_ne_zero _ (by simpa [he] using (quotient_mul digits).symm)
  unfold val
  rw [← Nat.cast_add, ← Finsupp.add_apply,
    ← Nat.factorization_mul hn (denom_pos digits).ne', quotient_mul]

theorem legendre (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (p-1) * n.factorial.factorization p + (Nat.digits p n).sum = n := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_add_cancel (Nat.digit_sum_le p n)

def gap (digits : List ℕ) : ℤ :=
  (digits.multinomial.factorization 2 : ℤ) - (digits.multinomial.factorization 5 : ℤ)

theorem gap_balance (digits : List ℕ) :
    4 * gap digits = u digits - 4 * ((Nat.digits 2 digits.sum).sum : ℤ) +
      ((Nat.digits 5 digits.sum).sum : ℤ) := by
  have h₂ := legendre 2 Nat.prime_two digits.sum
  have h₅ := legendre 5 (by decide) digits.sum
  have he₂ := factorization_balance digits 2
  have he₅ := factorization_balance digits 5
  have h₂' := congrArg (fun k : ℕ => (k : ℤ)) h₂
  have h₅' := congrArg (fun k : ℕ => (k : ℤ)) h₅
  norm_num only [Nat.reduceSub, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h₂' h₅'
  simp only [gap, u]
  omega

theorem reconstruct (a b : List ℕ) (hs : a.sum = b.sum)
    (hu : u a = u b) (hv : v a = v b) (hw : w a = w b) :
    val b 2 - val a 2 = e b - e a ∧ val b 3 = val a 3 ∧
      val b 5 - val a 5 = e b - e a ∧ val b 7 - val a 7 = e b - e a := by
  unfold u at hu
  unfold v at hv
  unfold w at hw
  unfold e
  rw [hs] at hu hv
  omega

theorem frozen_compression (n : ℕ) (cap : ℤ)
    (h : (digitCoefficient n).factorization 2 ≤
      (digitCoefficient n).factorization 5 + cap) :
    let digits := Nat.digits 10 n
    0 ≤ u digits ∧ u digits ≤ 4 * ((Nat.digits 2 digits.sum).sum : ℤ) -
      ((Nat.digits 5 digits.sum).sum : ℤ) + 4 * cap ∧
      -(7 * u digits) ≤ 3 * v digits ∧ v digits ≤ u digits ∧
      0 ≤ w digits ∧ 6 * w digits ≤ u digits := by
  dsimp
  generalize hd : Nat.digits 10 n = digits
  unfold digitCoefficient at h
  rw [hd] at h
  have hg := gap_balance digits
  have hb := digit_bounds digits (fun _ hx => Nat.digits_lt_base (b := 10) (m := n) (by decide) (hd.symm ▸ hx))
  unfold gap at hg
  change (digits.multinomial.factorization 2 : ℤ) ≤
    (digits.multinomial.factorization 5 : ℤ) + cap at h
  omega

private theorem extra_val_zero (digits : List ℕ) (decimals : ∀ d ∈ digits, d < 10)
    (p : ℕ) (h₂ : p ≠ 2) (h₃ : p ≠ 3) (h₅ : p ≠ 5) (h₇ : p ≠ 7) :
    val digits p = 0 := by
  induction digits with
  | nil => simp [val, denom]
  | cons d ds ih =>
    have hd := decimals _ List.mem_cons_self
    rw [val_cons, ih (fun _ hx => decimals _ (List.mem_cons_of_mem _ hx)), add_zero]
    apply Nat.cast_eq_zero.mpr
    by_cases hp : p.Prime
    · by_cases hp10 : p < 10
      · have small : ∀ q : Fin 10, q.val.Prime →
            q.val = 2 ∨ q.val = 3 ∨ q.val = 5 ∨ q.val = 7 := by decide +kernel
        rcases small ⟨p, hp10⟩ hp with h | h | h | h
        · exact (h₂ h).elim
        · exact (h₃ h).elim
        · exact (h₅ h).elim
        · exact (h₇ h).elim
      · exact Nat.factorization_factorial_eq_zero_of_lt (by omega)
    · exact Nat.factorization_eq_zero_of_not_prime _ hp

private theorem seventy_val (p : ℕ) :
    (70 : ℕ).factorization p = if p = 2 ∨ p = 5 ∨ p = 7 then 1 else 0 := by
  have h₂ := Nat.Prime.factorization Nat.prime_two
  have h₅ := Nat.Prime.factorization (by decide : Nat.Prime 5)
  have h₇ := Nat.Prime.factorization (by decide : Nat.Prime 7)
  rw [show (70 : ℕ) = 2 * 5 * 7 by decide,
    Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_mul (by decide) (by decide), h₂, h₅, h₇]
  by_cases h2 : p = 2
  · simp [h2]
  by_cases h5 : p = 5
  · simp [h5]
  by_cases h7 : p = 7
  · simp [h7]
  simp [h2, h5, h7]

theorem denominator_progression (a b : List ℕ) (decA : ∀ d ∈ a, d < 10)
    (decB : ∀ d ∈ b, d < 10) (hs : a.sum = b.sum)
    (hu : u a = u b) (hv : v a = v b) (hw : w a = w b)
    (k : ℕ) (hk : e b - e a = (k : ℤ)) : denom b = 70 ^ k * denom a := by
  have hr := reconstruct a b hs hu hv hw
  have hpow : (70 : ℕ) ^ k ≠ 0 := pow_ne_zero k (by decide)
  apply Nat.eq_of_factorization_eq (denom_pos b).ne' (Nat.mul_ne_zero hpow (denom_pos a).ne')
  intro p
  rw [Nat.factorization_mul (pow_ne_zero k (by decide : (70 : ℕ) ≠ 0)) (denom_pos a).ne', Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, seventy_val]
  by_cases h₂ : p = 2
  · subst p
    simp only [true_or, ite_true, mul_one]
    unfold val at hr
    omega
  by_cases h₃ : p = 3
  · subst p
    simp only [show ¬ (3 : ℕ) = 2 by decide, show ¬ (3 : ℕ) = 5 by decide,
      show ¬ (3 : ℕ) = 7 by decide, or_false, ite_false, mul_zero, zero_add]
    unfold val at hr
    omega
  by_cases h₅ : p = 5
  · subst p
    simp only [true_or, or_true, ite_true, mul_one]
    unfold val at hr
    omega
  by_cases h₇ : p = 7
  · subst p
    simp only [or_true, ite_true, mul_one]
    unfold val at hr
    omega
  have hA := extra_val_zero a decA p h₂ h₃ h₅ h₇
  have hB := extra_val_zero b decB p h₂ h₃ h₅ h₇
  simp only [val, Nat.cast_eq_zero] at hA hB
  simp [h₂, h₅, h₇, hA, hB]

theorem coefficient_progression (a b : List ℕ) (decA : ∀ d ∈ a, d < 10)
    (decB : ∀ d ∈ b, d < 10) (hs : a.sum = b.sum)
    (hu : u a = u b) (hv : v a = v b) (hw : w a = w b)
    (k : ℕ) (hk : e b - e a = (k : ℤ)) :
    a.multinomial = 70 ^ k * b.multinomial := by
  have hA := quotient_mul a
  have hB := quotient_mul b
  have hd := denominator_progression a b decA decB hs hu hv hw k hk
  apply Nat.eq_of_mul_eq_mul_right (denom_pos a)
  calc
    _ = b.sum.factorial := by simpa only [hs] using hA
    _ = b.multinomial * denom b := hB.symm
    _ = _ := by rw [hd]; ac_rfl

#print axioms DigitCompression.digit_bounds
#print axioms DigitCompression.reconstruct
#print axioms DigitCompression.frozen_compression
#print axioms DigitCompression.coefficient_progression

end DigitCompression
