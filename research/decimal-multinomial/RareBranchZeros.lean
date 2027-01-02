import SevenCarry

namespace DigitCompression

private def zeros (digits : List ℕ) : ℕ := digits.count 0

private theorem digit_factorial_bound (d : ℕ) (hd : d < 10) :
    10 * d.factorial ≤ 4 ^ d * 2 ^ digitGap d *
      10 ^ (d.factorial.factorization 5 + if d = 0 then 1 else 0) := by
  have table : ∀ a : Fin 10, 10 * a.val.factorial ≤ 4 ^ a.val * 2 ^ digitGap a.val *
      10 ^ (a.val.factorial.factorization 5 + if a.val = 0 then 1 else 0) := by
    decide +kernel
  exact table ⟨d, hd⟩

private theorem list_factorial_bound (ds : List ℕ) (small : ∀ d ∈ ds, d < 10) :
    10 ^ ds.length * denom ds ≤ 4 ^ ds.sum * 2 ^ (ds.map digitGap).sum *
      10 ^ ((denom ds).factorization 5 + zeros ds) := by
  induction ds with
  | nil => decide +kernel
  | cons d ds ih =>
    have hd := digit_factorial_bound d (small _ List.mem_cons_self)
    have hs := ih (fun a ha => small a (List.mem_cons_of_mem _ ha))
    have hf := Nat.factorization_mul (Nat.factorial_ne_zero d) (denom_pos ds).ne'
    change 10 ^ (ds.length + 1) * (d.factorial * denom ds) ≤
      4 ^ (d + ds.sum) * 2 ^ (digitGap d + (ds.map digitGap).sum) *
        10 ^ ((d.factorial * denom ds).factorization 5 + zeros (d :: ds))
    rw [hf, Finsupp.add_apply]
    have hz : zeros (d :: ds) = zeros ds + (if d = 0 then 1 else 0) := by
      by_cases e : d = 0 <;> simp [zeros, e]
    rw [hz, show d.factorial.factorization 5 + (denom ds).factorization 5 +
        (zeros ds + if d = 0 then 1 else 0) =
        (d.factorial.factorization 5 + if d = 0 then 1 else 0) +
          ((denom ds).factorization 5 + zeros ds) by omega]
    simp only [pow_add, pow_one]
    convert Nat.mul_le_mul hd hs using 1 <;> ring

private theorem binary_sum_bound (s : ℕ) (hs : 251 ≤ s) :
    24 * (Nat.digits 2 s).sum ≤ s := by
  by_cases hsmall : s < 256
  · have test : ∀ i : Fin 5, 24 * (Nat.digits 2 (251+i.val)).sum ≤ 251+i.val := by
      decide +kernel
    have ht := test ⟨s-251, by omega⟩
    simpa only [Nat.add_sub_of_le hs] using ht
  · let k := Nat.log 2 s
    have spos : s ≠ 0 := by omega
    have hk : 8 ≤ k := (Nat.le_log_iff_pow_le (by decide) spos).2 (by norm_num; omega)
    have hpow : ∀ k : ℕ, 8 ≤ k → 24 * (k+1) ≤ 2^k := by
      intro k bound
      induction k, bound using Nat.le_induction with
      | base => decide
      | succ q hq ih =>
        rw [pow_succ]
        omega
    have hsum : (Nat.digits 2 s).sum ≤ (Nat.digits 2 s).length := by
      simpa using List.sum_le_length_nsmul (Nat.digits 2 s) 1 (fun d hd => by
        have := Nat.digits_lt_base (by decide : 1 < (2 : ℕ)) hd
        omega)
    rw [Nat.length_digits 2 s (by decide) spos] at hsum
    exact (Nat.mul_le_mul_left _ hsum).trans ((hpow k hk).trans (Nat.pow_log_le_self 2 spos))

set_option exponentiation.threshold 10000 in
set_option maxRecDepth 12000 in
private theorem factorial_growth (s : ℕ) (hs : 251 ≤ s) :
    10 ^ (12 * 268) * (4 ^ 12 * 2 ^ 2 * 10 ^ 3) ^ s ≤ s.factorial ^ 12 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s h ih =>
    have step : 4 ^ 12 * 2 ^ 2 * 10 ^ 3 ≤ (s+1)^12 := by
      exact (show 4 ^ 12 * 2 ^ 2 * 10 ^ 3 ≤ (252:ℕ)^12 by decide).trans
        (Nat.pow_le_pow_left (by omega) 12)
    calc
      10 ^ (12 * 268) * (4 ^ 12 * 2 ^ 2 * 10 ^ 3) ^ (s+1) =
          (10 ^ (12 * 268) * (4 ^ 12 * 2 ^ 2 * 10 ^ 3) ^ s) *
            (4 ^ 12 * 2 ^ 2 * 10 ^ 3) := by
              rw [pow_succ _ s]
              exact (mul_assoc _ _ _).symm
      _ ≤ s.factorial ^ 12 * (s+1)^12 := Nat.mul_le_mul ih step
      _ = (s+1).factorial ^ 12 := by
        rw [← mul_pow, Nat.mul_comm s.factorial, ← Nat.factorial_succ]

/-- In the small two-adic branch with large digit sum, at least 269 zero
digits remain after removing any number of actual trailing zeros. -/
theorem zeros_above_268_in_small_two_adic_branch (n t : ℕ) (nonzero : n ≠ 0)
    (fixed : digitCoefficient n = n) (adics : n.factorization 2 ≤ n.factorization 5)
    (trailing : 10 ^ t ∣ n) (large : 251 ≤ (Nat.digits 10 n).sum) :
    t + 268 < (Nat.digits 10 n).count 0 := by
  let ds := Nat.digits 10 n
  let s := ds.sum
  let u₀ := (ds.map digitGap).sum
  let d₅ := (denom ds).factorization 5
  let z := zeros ds
  have small : ∀ d ∈ ds, d < 10 := fun _ hd => Nat.digits_lt_base (by decide) hd
  have mul_eq : n * denom ds = s.factorial := by
    have hh := quotient_mul ds
    change ds.multinomial = n at fixed
    rwa [fixed] at hh
  have hgap : 6 * u₀ ≤ s := by
    have hcmp := frozen_compression n 0 (by simpa [fixed] using adics)
    dsimp only at hcmp
    have hsbin := binary_sum_bound s large
    have hu := digitGap_sum ds small
    change (u₀ : ℤ) = u ds at hu
    have hub : u ds ≤ 4 * ((Nat.digits 2 s).sum : ℤ) := by
      change _ ∧ u ds ≤ 4 * ((Nat.digits 2 s).sum : ℤ) -
        ((Nat.digits 5 s).sum : ℤ) + 4 * 0 ∧ _ at hcmp
      omega
    omega
  have hfive : 4 * (t + d₅) ≤ s := by
    have hp : Nat.Prime 5 := by decide
    have h5 : 5 ^ t ∣ n := (pow_dvd_pow_of_dvd (by decide : (5 : ℕ) ∣ 10) t).trans trailing
    have hval := (hp.pow_dvd_iff_le_factorization nonzero).1 h5
    have hf := legendre 5 hp s
    have hbalance := factorization_balance ds 5
    have fixed' : ds.multinomial = n := fixed
    rw [fixed'] at hbalance
    change (n.factorization 5 : ℤ) + (d₅ : ℤ) = (s.factorial.factorization 5 : ℤ) at hbalance
    omega
  have strict : s.factorial < 4 ^ s * 2 ^ u₀ * 10 ^ (d₅ + z) := by
    rw [← mul_eq]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_base_pow_length_digits (by decide : 1 < (10:ℕ)))
      (denom_pos ds)).trans_le (list_factorial_bound ds small)
  by_contra fail
  have hz : z ≤ t + 268 := by change ¬ t + 268 < z at fail; omega
  have largepow := factorial_growth s large
  have smallerpow := (pow_lt_pow_iff_left₀ (by positivity : 0 ≤ s.factorial)
    (by positivity : 0 ≤ 4 ^ s * 2 ^ u₀ * 10 ^ (d₅ + z)) (by decide : (12 : ℕ) ≠ 0)).2 strict
  have hle : (4 ^ s * 2 ^ u₀ * 10 ^ (d₅ + z)) ^ 12 ≤
      10 ^ (12 * 268) * (4 ^ 12 * 2 ^ 2 * 10 ^ 3) ^ s := by
    simp only [mul_pow, ← pow_mul]
    have e₁ : s*12=12*s := by omega
    have e₂ : u₀*12≤2*s := by omega
    have e₃ : (d₅+z)*12≤3*s+12*268 := by omega
    rw [e₁]
    have h := Nat.mul_le_mul
      (Nat.mul_le_mul_left ((4:ℕ)^(12*s)) (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) e₂))
      (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) e₃)
    simpa only [pow_add, mul_assoc, mul_left_comm, mul_comm] using h
  exact (not_lt_of_ge (hle.trans largepow)) smallerpow

private theorem digits_binary_sum_le_length (s : ℕ) :
    (Nat.digits 2 s).sum ≤ (Nat.digits 2 s).length := by
  simpa using List.sum_le_length_nsmul (Nat.digits 2 s) 1 (fun d hd => by
    have := Nat.digits_lt_base (by decide : 1 < (2 : ℕ)) hd
    omega)

private theorem binary_length_after_255 (s : ℕ) (hs : 255 ≤ s) :
    (Nat.digits 2 s).length ≤ 8 + (s - 255) := by
  have above : ∀ s : ℕ, 255 ≤ s → s < 2 ^ (8 + (s - 255)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n h ih =>
      rw [show 8 + (n + 1 - 255) = 8 + (n - 255) + 1 by omega, pow_succ]
      omega
  have spos : s ≠ 0 := by omega
  rw [Nat.length_digits 2 s (by decide) spos]
  have hlog : Nat.log 2 s < 8 + (s - 255) := by
    by_contra! hc
    have hpow := (Nat.le_log_iff_pow_le (by decide : 1 < (2 : ℕ)) spos).1 hc
    exact (not_le_of_gt (above s hs)) hpow
  omega

private theorem rearrange_products (a b c d e f : ℕ) :
    a*d*(b*e)*(c*f) = (a*b*c)*(d*e*f) := by
  ac_rfl

set_option exponentiation.threshold 10000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem factorial_growth_after_255 (s : ℕ) (hs : 255 ≤ s) :
    4 ^ (4*s) * 2 ^ (16*(8+(s-255))) * 10 ^ (s + 4*277) ≤ s.factorial ^ 4 := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s h ih =>
    have step : 4^4 * 2^16 * 10 ≤ (s+1)^4 := by
      exact (show 4^4 * 2^16 * 10 ≤ (256:ℕ)^4 by decide).trans
        (Nat.pow_le_pow_left (by omega) 4)
    calc
      4 ^ (4*(s+1)) * 2 ^ (16*(8+(s+1-255))) * 10 ^ (s+1+4*277) =
          (4 ^ (4*s) * 2 ^ (16*(8+(s-255))) * 10 ^ (s+4*277)) *
            (4^4 * 2^16 * 10) := by
              rw [show 4*(s+1)=4*s+4 by omega,
                show 16*(8+(s+1-255))=16*(8+(s-255))+16 by omega,
                show s+1+4*277=s+4*277+1 by omega, pow_add (4:ℕ) (4*s) 4, pow_add (2:ℕ) (16*(8+(s-255))) 16,
                pow_add (10:ℕ) (s+4*277) 1, pow_one]
              exact rearrange_products _ _ _ _ _ _
      _ ≤ s.factorial ^ 4 * (s+1)^4 := Nat.mul_le_mul ih step
      _ = (s+1).factorial ^ 4 := by
            calc
              s.factorial ^ 4 * (s+1)^4 = ((s+1)*s.factorial)^4 := by
                rw [mul_pow, Nat.mul_comm (s.factorial ^ 4)]
              _ = (s+1).factorial ^ 4 := by rw [Nat.factorial_succ]

set_option exponentiation.threshold 10000 in
set_option maxRecDepth 12000 in
private theorem factorial_growth_at_252_to_254 (s : ℕ) (a : 252 ≤ s) (b : s < 255) :
    4 ^ (4*s) *
      2 ^ (4*(4*(Nat.digits 2 s).sum - (Nat.digits 5 s).sum)) *
      10 ^ (s - (Nat.digits 5 s).sum + 4*277) ≤ s.factorial ^ 4 := by
  have h : s = 252 ∨ s = 253 ∨ s = 254 := by omega
  rcases h with h|h|h <;> subst s <;> norm_num

/-- Any decimal fixed point in the small two-adic branch and with digit sum
at least 252 has at least 278 nontrailing zeros. -/
theorem zeros_above_277_in_small_two_adic_branch (n t : ℕ) (nonzero : n ≠ 0)
    (fixed : digitCoefficient n = n) (adics : n.factorization 2 ≤ n.factorization 5)
    (trailing : 10 ^ t ∣ n) (large : 252 ≤ (Nat.digits 10 n).sum) :
    t + 277 < (Nat.digits 10 n).count 0 := by
  let ds := Nat.digits 10 n
  let s := ds.sum
  let gap := (ds.map digitGap).sum
  let d₅ := (denom ds).factorization 5
  let z := zeros ds
  have small : ∀ d ∈ ds, d < 10 := fun _ hd => Nat.digits_lt_base (by decide) hd
  have mul_eq : n * denom ds = s.factorial := by
    have hh := quotient_mul ds
    change ds.multinomial = n at fixed
    rwa [fixed] at hh
  have gap_bound : gap ≤ 4*(Nat.digits 2 s).sum - (Nat.digits 5 s).sum := by
    have hcmp := frozen_compression n 0 (by simpa [fixed] using adics)
    dsimp only at hcmp
    have hu := digitGap_sum ds small
    change (gap : ℤ) = u ds at hu
    have hb := hcmp.2.1
    change u ds ≤ 4*((Nat.digits 2 s).sum : ℤ) - ((Nat.digits 5 s).sum : ℤ) + 4*0 at hb
    omega
  have five_bound : 4*(t+d₅) ≤ s - (Nat.digits 5 s).sum := by
    have hp : Nat.Prime 5 := by decide
    have hdvd : 5 ^ t ∣ n := (pow_dvd_pow_of_dvd (by decide : (5 : ℕ) ∣ 10) t).trans trailing
    have hval := (hp.pow_dvd_iff_le_factorization nonzero).1 hdvd
    have hf := legendre 5 hp s
    have hbalance := factorization_balance ds 5
    have fixed' : ds.multinomial = n := fixed
    rw [fixed'] at hbalance
    change (n.factorization 5 : ℤ) + (d₅ : ℤ) = (s.factorial.factorization 5 : ℤ) at hbalance
    omega
  have strict : s.factorial < 4 ^ s * 2 ^ gap * 10 ^ (d₅ + z) := by
    rw [← mul_eq]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_base_pow_length_digits (by decide : 1 < (10:ℕ)))
      (denom_pos ds)).trans_le (list_factorial_bound ds small)
  by_contra fail
  have z_bound : z ≤ t + 277 := by
    change ¬ t + 277 < z at fail
    omega
  have hstrict := (pow_lt_pow_iff_left₀ (by positivity : 0 ≤ s.factorial)
    (by positivity : 0 ≤ 4 ^ s * 2 ^ gap * 10 ^ (d₅ + z))
    (by decide : (4 : ℕ) ≠ 0)).2 strict
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show s*4 = 4*s by omega] at hstrict
  apply (not_lt_of_ge ?_) hstrict
  have expo_five : (d₅+z)*4 ≤ s - (Nat.digits 5 s).sum + 4*277 := by omega
  by_cases h : 255 ≤ s
  · have bit_bound := (digits_binary_sum_le_length s).trans (binary_length_after_255 s h)
    have bound₂ : gap*4 ≤ 16*(8+(s-255)) := by omega
    have bound₅ : (d₅+z)*4 ≤ s+4*277 := by omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) bound₂))
      (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) bound₅)).trans
        (factorial_growth_after_255 s h)
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : gap*4 ≤
        4*(4*(Nat.digits 2 s).sum - (Nat.digits 5 s).sum))))
      (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) expo_five)).trans
        (factorial_growth_at_252_to_254 s large (by omega))

end DigitCompression

#print axioms DigitCompression.zeros_above_268_in_small_two_adic_branch

#print axioms DigitCompression.zeros_above_277_in_small_two_adic_branch
