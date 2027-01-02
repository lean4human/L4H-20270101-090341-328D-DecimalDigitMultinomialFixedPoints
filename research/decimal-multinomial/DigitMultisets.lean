import Target
import Mathlib.NumberTheory.Padics.PadicVal.Basic

theorem nonzero_digit_sum (ds : List Nat) : (ds.filter (· != 0)).sum = ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      by_cases h : d = 0
      · subst d
        simp [ih]
      · simp [h, ih]

theorem multinomial_filter_nonzero (ds : List Nat) :
    (ds.filter (· != 0)).multinomial = ds.multinomial := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      by_cases h : d = 0
      · subst d
        simp [List.multinomial_cons, ih]
      · simp [h, List.multinomial_cons, ih]

theorem multinomial_permutation {ds es : List Nat} (h : ds.Perm es) :
    ds.multinomial = es.multinomial := by
  change (ds : Multiset Nat).multinomial = (es : Multiset Nat).multinomial
  exact congrArg Multiset.multinomial (Quot.sound h)

theorem digitCoefficient_eq_of_nonzero_digit_perm (n : Nat) (ds : List Nat)
    (h : ds.Perm ((Nat.digits 10 n).filter (· != 0))) :
    digitCoefficient n = ds.multinomial := by
  rw [digitCoefficient, multinomial_permutation h, multinomial_filter_nonzero]

example : digitCoefficient 0 = 1 := by decide +kernel
example : digitCoefficient 1 = 1 := by decide +kernel
example : digitCoefficient 1512 = 1512 := by decide +kernel
theorem fixed_point_multiset_mod_nine (n : Nat) (ds : List Nat)
    (h : ds.Perm ((Nat.digits 10 n).filter (· != 0)))
    (hf : digitCoefficient n = n) : Nat.ModEq 9 ds.multinomial ds.sum := by
  have hs : ds.sum = (Nat.digits 10 n).sum := h.sum_nat.trans (nonzero_digit_sum _)
  rw [← digitCoefficient_eq_of_nonzero_digit_perm n ds h, hf, hs]
  exact Nat.modEq_digits_sum 9 10 (by decide) n

private theorem list_multinomial_factorial_identity (ds : List ℕ) :
    (ds.map Nat.factorial).prod * ds.multinomial = ds.sum.factorial := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      simp only [List.map_cons, List.prod_cons, List.multinomial_cons, List.sum_cons]
      calc
        d.factorial * (ds.map Nat.factorial).prod *
            ((d + ds.sum).choose d * ds.multinomial) =
          (ds.sum + d).choose d * ((ds.map Nat.factorial).prod * ds.multinomial) *
            d.factorial := by rw [Nat.add_comm ds.sum d]; ring
        _ = (d + ds.sum).factorial := by
          rw [ih, Nat.add_choose_mul_factorial_mul_factorial, Nat.add_comm ds.sum d]

private theorem digit_factorial_valuation :
    ∀ d : Fin 10, 0 < d.val → 2 * padicValNat 3 d.val.factorial + 1 ≤ d.val := by decide +kernel

private theorem factorial_product_valuation_bound (ds : List ℕ)
    (hd : ∀ d ∈ ds, 0 < d ∧ d < 10) :
    2 * padicValNat 3 (ds.map Nat.factorial).prod + ds.length ≤ ds.sum := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction ds with
  | nil => simp
  | cons d ds ih =>
      have h := hd d (by simp)
      have rest : ∀ e ∈ ds, 0 < e ∧ e < 10 := fun e he => hd e (by simp [he])
      have one : 2 * padicValNat 3 d.factorial + 1 ≤ d :=
        digit_factorial_valuation ⟨d, h.2⟩ h.1
      have nonzero : (ds.map Nat.factorial).prod ≠ 0 := by
        apply List.prod_ne_zero
        simp [Nat.factorial_ne_zero]
      simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
      rw [padicValNat.mul (Nat.factorial_ne_zero _) nonzero]
      have tail := ih rest
      omega

-- The scanner chooses places so that even the largest possible digit sum
-- takes at most that many ternary places.
theorem nine_dvd_multinomial_of_digit_count (ds : List ℕ) (places : ℕ)
    (hd : ∀ d ∈ ds, 0 < d ∧ d < 10)
    (hplaces : 9 * ds.length < 3 ^ places) (hcount : 2 * places + 4 ≤ ds.length) :
    9 ∣ ds.multinomial := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdigitSum : ds.sum ≤ 9 * ds.length := by
    have h := List.sum_le_length_nsmul ds 9 fun d hdmem => (Nat.lt_succ_iff.mp (hd d hdmem).2)
    simpa [Nat.mul_comm] using h
  have hlen := (Nat.digits_length_le_iff (b := 3) (k := places) (by decide) ds.sum).2
    (lt_of_le_of_lt hdigitSum hplaces)
  have hsum := List.sum_le_length_nsmul (Nat.digits 3 ds.sum) 2
    (fun d hdigit => Nat.lt_succ_iff.mp (Nat.digits_lt_base (by decide) hdigit))
  change (Nat.digits 3 ds.sum).sum ≤ (Nat.digits 3 ds.sum).length * 2 at hsum
  have hLegendre := sub_one_mul_padicValNat_factorial (p := 3) ds.sum
  change 2 * padicValNat 3 ds.sum.factorial = ds.sum - (Nat.digits 3 ds.sum).sum at hLegendre
  have nonzero : (ds.map Nat.factorial).prod ≠ 0 := by
    apply List.prod_ne_zero
    simp [Nat.factorial_ne_zero]
  have hcoeff : ds.multinomial ≠ 0 := by
    exact (Multiset.multinomial_pos (ds : Multiset ℕ)).ne'
  rw [← list_multinomial_factorial_identity ds, padicValNat.mul nonzero hcoeff] at hLegendre
  have hproduct := factorial_product_valuation_bound ds hd
  change 3 ^ 2 ∣ ds.multinomial
  apply (Nat.pow_dvd_iff_le_padicValNat (by decide) hcoeff).2
  omega
