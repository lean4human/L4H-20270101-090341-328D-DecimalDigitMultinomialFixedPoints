import DigitCompression

namespace DigitCompression

/-- Extra decimal exponent paid for by a nonzero digit's factorial. -/
def zeroBudgetBonus (d : ℕ) : ℕ := min 2 (d / 3)

private theorem digit_factorial_bound_all (d : ℕ) (hd : d < 10) :
    10 * d.factorial * 10 ^ zeroBudgetBonus d ≤ 10 ^ (d + if d = 0 then 1 else 0) := by
  have table : ∀ a : Fin 10, 10 * a.val.factorial * 10 ^ zeroBudgetBonus a.val ≤
      10 ^ (a.val + if a.val = 0 then 1 else 0) := by
    decide +kernel
  exact table ⟨d,hd⟩

private theorem list_factorial_bound_all (ds : List ℕ) (small : ∀ d ∈ ds, d < 10) :
    10 ^ ds.length * denom ds * 10 ^ (ds.map zeroBudgetBonus).sum ≤ 10 ^ (ds.sum + ds.count 0) := by
  induction ds with
  | nil => decide +kernel
  | cons d ds ih =>
    have hd := digit_factorial_bound_all d (small _ List.mem_cons_self)
    have hs := ih (fun a ha => small a (List.mem_cons_of_mem _ ha))
    change 10 ^ (ds.length + 1) * (d.factorial * denom ds) *
        10 ^ (zeroBudgetBonus d + (ds.map zeroBudgetBonus).sum) ≤
      10 ^ (d + ds.sum + (d :: ds).count 0)
    have hz : (d::ds).count 0 = ds.count 0 + (if d = 0 then 1 else 0) := by
      by_cases he : d = 0 <;> simp [he]
    rw [hz, show d + ds.sum + (ds.count 0 + if d = 0 then 1 else 0) =
        (d + if d = 0 then 1 else 0) + (ds.sum + ds.count 0) by omega]
    simp only [pow_add,pow_one]
    convert Nat.mul_le_mul hd hs using 1 <;> ring

set_option exponentiation.threshold 5000 in
set_option maxRecDepth 10000 in
private theorem factorial_fourth_bound_all (s : ℕ) (hs : 253 ≤ s) :
    10 ^ (5*s+4*183) ≤ s.factorial ^ 4 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s h ih =>
    have step : 10^5 ≤ (s+1)^4 := by
      exact (show 10^5 ≤ (254:ℕ)^4 by decide).trans
        (Nat.pow_le_pow_left (by omega) 4)
    calc
      10 ^ (5*(s+1)+4*183) =
          10 ^ (5*s+4*183) * 10^5 := by rw [← pow_add]; congr 1
      _ ≤ s.factorial^4 * (s+1)^4 := Nat.mul_le_mul ih step
      _ = (s+1).factorial^4 := by rw [← mul_pow, Nat.mul_comm, ← Nat.factorial_succ]

/-- All fixed points in the large digit-sum range have at least 184 zero
digits besides any specified trailing-zero factor, plus the
five-adic denominator valuation and the sum of the digit bonuses. -/
theorem all_branch_nontrailing_zeros (n t : ℕ) (nonzero : n ≠ 0)
    (fixed : digitCoefficient n = n) (trailing : 10 ^ t ∣ n)
    (large : 252 ≤ (Nat.digits 10 n).sum) :
    t + (denom (Nat.digits 10 n)).factorization 5 +
      ((Nat.digits 10 n).map zeroBudgetBonus).sum + 183 < (Nat.digits 10 n).count 0 := by
  let ds := Nat.digits 10 n
  let s := ds.sum
  let d₅ := (denom ds).factorization 5
  let bonus := (ds.map zeroBudgetBonus).sum
  let z := ds.count 0
  have small : ∀ d ∈ ds, d < 10 := fun _ hd => Nat.digits_lt_base (by decide) hd
  have mul_eq : n * denom ds = s.factorial := by
    have hh := quotient_mul ds
    change ds.multinomial = n at fixed
    rwa [fixed] at hh
  have five_bound : 4*(t+d₅) + (Nat.digits 5 s).sum ≤ s := by
    have hp : Nat.Prime 5 := by decide
    have hdvd : 5 ^ t ∣ n := (pow_dvd_pow_of_dvd (by decide : (5 : ℕ) ∣ 10) t).trans trailing
    have hval := (hp.pow_dvd_iff_le_factorization nonzero).1 hdvd
    have hf := legendre 5 hp s
    have hbalance := factorization_balance ds 5
    have fixed' : ds.multinomial = n := fixed
    rw [fixed'] at hbalance
    change (n.factorization 5 : ℤ) + (d₅ : ℤ) = (s.factorial.factorization 5 : ℤ) at hbalance
    omega
  have strict : s.factorial * 10 ^ bonus < 10 ^ (s + z) := by
    rw [← mul_eq]
    exact (Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_base_pow_length_digits (by decide : 1 < (10:ℕ)))
        (denom_pos ds)) (by positivity)).trans_le (list_factorial_bound_all ds small)
  by_contra fail
  have z_bound : z ≤ t + d₅ + bonus + 183 := by
    change ¬ t + d₅ + bonus + 183 < z at fail
    omega
  by_cases h : 253 ≤ s
  · have hstrict := (pow_lt_pow_iff_left₀ (by positivity : 0 ≤ s.factorial * 10^bonus)
        (by positivity : 0 ≤ 10 ^ (s+z)) (by decide : (4 : ℕ) ≠ 0)).2 strict
    rw [mul_pow, ← pow_mul, ← pow_mul] at hstrict
    have bound : (s+z)*4 ≤ (5*s+4*183) + bonus*4 := by omega
    apply (not_lt_of_ge ?_) hstrict
    exact (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) bound).trans
      (by rw [pow_add]; exact Nat.mul_le_mul_right _ (factorial_fourth_bound_all s h))
  · have hs : s = 252 := Nat.le_antisymm (by omega) large
    rw [hs] at five_bound strict
    have hsum : (Nat.digits 5 252).sum = 4 := by decide +kernel
    rw [hsum] at five_bound
    have bound : 252+z ≤ 497+bonus := by omega
    apply (not_lt_of_ge ?_) strict
    exact (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) bound).trans
      (by rw [pow_add]; exact Nat.mul_le_mul_right _ (by decide +kernel : 10^497 ≤ (252:ℕ).factorial))

end DigitCompression

#print axioms DigitCompression.all_branch_nontrailing_zeros
