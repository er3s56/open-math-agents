import Mathlib

/-! Pascal-row modular quarter partitions from two nonzero base-p digit groups. -/

namespace PascalLucasQuarters

open Finset

private theorem lucas_one {p : ℕ} [Fact p.Prime] (x y : ℕ) :
    (x.choose y : ZMod p) =
    ((x % p).choose (y % p) : ZMod p) * ((x / p).choose (y / p) : ZMod p) := by
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 Choose.choose_modEq_choose_mod_mul_choose_div_nat

/-- Lucas's factorization with whole low and high digit groups. -/
theorem choose_separated_digits {p : ℕ} [Fact p.Prime] (e a b u v : ℕ)
    (ha : a < p^e) (hu : u < p^e) :
    ((a + p^e*b).choose (u + p^e*v) : ZMod p) =
      (a.choose u : ZMod p) * (b.choose v : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction e generalizing a u with
  | zero =>
    simp only [pow_zero] at ha hu
    have h1 : a = 0 := by omega
    have h2 : u = 0 := by omega
    simp [h1, h2]
  | succ e ih =>
    have low (x z : ℕ) : (x + p^(e+1)*z) % p = x % p := by
      simp [pow_succ', Nat.mul_assoc]
    have high (x z : ℕ) : (x + p^(e+1)*z) / p = x / p + p^e*z := by
      simp [pow_succ', Nat.mul_assoc, Nat.add_mul_div_left _ _ hp]
    have h1 : a / p < p^e := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_succ] using ha)
    have h2 : u / p < p^e := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_succ] using hu)
    rw [lucas_one (a + p^(e+1)*b) (u + p^(e+1)*v), low, low, high, high, ih _ _ h1 h2,
      ← mul_assoc, ← lucas_one]

def parityIndices (n : ℕ) : Bool → Finset ℕ
  | false => (range (n+1)).filter Even
  | true => (range (n+1)).filter (fun k => ¬Even k)

theorem parity_weight (n : ℕ) (hn : 0 < n) (s : Bool) :
    ∑ k ∈ parityIndices n s, n.choose k = 2^(n-1) := by
  let E := parityIndices n false
  let O := parityIndices n true
  let f (k : ℕ) : ℤ := n.choose k
  have split (g : ℕ → ℤ) : ∑ k ∈ E, g k + ∑ k ∈ O, g k = ∑ k ∈ range (n+1), g k :=
    sum_filter_add_sum_filter_not _ _ _
  have ht : ∑ k ∈ E, f k + ∑ k ∈ O, f k = (2:ℤ)^n := by
    rw [split]
    dsimp [f]
    exact_mod_cast Nat.sum_range_choose n
  let signed (k : ℕ) : ℤ := (-1)^k * f k
  have he : ∑ k ∈ E, signed k = ∑ k ∈ E, f k := by
    apply sum_congr rfl
    intro k hk
    have hev : Even k := (mem_filter.mp hk).2
    simp [signed, hev.neg_one_pow]
  have ho : ∑ k ∈ O, signed k = -(∑ k ∈ O, f k) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    have hod : Odd k := Nat.not_even_iff_odd.mp (mem_filter.mp hk).2
    simp [signed, hod.neg_one_pow]
  have hz := (split signed).trans (Int.alternating_sum_range_choose_of_ne hn.ne')
  rw [he, ho] at hz
  rcases n with _ | n
  · omega
  rw [pow_succ] at ht
  have evenSum : ∑ k ∈ E, f k = (2 : ℤ)^n := by omega
  have oddSum : ∑ k ∈ O, f k = (2 : ℤ)^n := by omega
  cases s with
  | false =>
    dsimp [f, E] at evenSum
    simp only [Nat.add_sub_cancel]
    exact_mod_cast evenSum
  | true =>
    dsimp [f, O] at oddSum
    simp only [Nat.add_sub_cancel]
    exact_mod_cast oddSum

def parityFlag (k : ℕ) : Bool := decide (¬Even k)

private theorem parity_mem {m k : ℕ} (s : Bool) :
    k ∈ parityIndices m s ↔ k ≤ m ∧ parityFlag k = s := by
  cases s <;> simp [parityIndices, parityFlag]

def color (q k : ℕ) := (parityFlag (k % q), parityFlag (k / q))

def cell (q n : ℕ) (z : Bool × Bool) : Finset ℕ :=
  (range (n+1)).filter (fun k => color q k = z)

private theorem decode {q u : ℕ} (hu : u < q) (v : ℕ) :
    ((u + q*v) % q, (u + q*v) / q) = (u, v) := by
  simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega : 0 < q),
    Nat.mod_eq_of_lt hu, Nat.div_eq_of_lt hu]

private theorem product_quarter {p : ℕ} [Fact p.Prime] (hp : 2 < p) (e a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) :
    (2:ZMod p)^(a-1) * 2^(b-1) = 2^(a+p^e*b-2) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have hq : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
  have hpos : 0 < p^e*b := Nat.mul_pos hq hb
  have he : (2:ZMod p)^(a+p^e*b) = 2^(a+b) := by
    rw [pow_add, pow_mul, ZMod.pow_card_pow, pow_add]
  apply mul_right_cancel₀ (pow_ne_zero 2 h2)
  rw [← pow_add, ← pow_add, ← pow_add,
    show (a-1)+(b-1)+2=a+b by omega, show a+p^e*b-2+2=a+p^e*b by omega, he]

/-- The color of k is determined by the parity of its low and high digit
groups. Each of the four actual color classes has the required quarter
weight modulo p, including the indices whose coefficient vanishes there. -/
theorem cell_quarter {p : ℕ} [Fact p.Prime] (hp : 2 < p) (e a b : ℕ)
    (ha : 0 < a) (haq : a < p^e) (hb : 0 < b) (z : Bool × Bool) :
    ∑ k ∈ cell (p^e) (a+p^e*b) z, ((a+p^e*b).choose k : ZMod p) =
      (2:ZMod p)^(a+p^e*b-2) := by
  let q := p^e
  let n := a + q*b
  let enc (x : ℕ × ℕ) := x.1 + q*x.2
  let D := parityIndices a z.1 ×ˢ parityIndices b z.2
  let G := D.image enc
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have dec {x : ℕ × ℕ} (hx : x ∈ D) : (enc x % q, enc x / q) = x := by
    have hxa := ((parity_mem _).mp (mem_product.mp hx).1).1
    exact decode (lt_of_le_of_lt hxa haq) _
  have inj : Set.InjOn enc D := by
    intro x hx y hy hxy
    exact (dec hx).symm.trans ((congrArg (fun k => (k % q, k / q)) hxy).trans (dec hy))
  have hGc : G ⊆ cell q n z := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    obtain ⟨hl, hr⟩ := mem_product.mp hx
    obtain ⟨hl1, hl2⟩ := (parity_mem _).mp hl
    obtain ⟨hr1, hr2⟩ := (parity_mem _).mp hr
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.add_le_add hl1 (Nat.mul_le_mul_left q hr1))), ?_⟩
    change (parityFlag (enc x % q), parityFlag (enc x / q)) = z
    rw [show enc x % q = x.1 from congrArg Prod.fst (dec hx),
        show enc x / q = x.2 from congrArg Prod.snd (dec hx), hl2, hr2]
  have hz {k : ℕ} (hk : k ∈ cell q n z) (hnot : k ∉ G) :
      (n.choose k : ZMod p) = 0 := by
    obtain ⟨hin, hc⟩ := mem_filter.mp hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hin)
    have hv : k/q ≤ b := by
      have hh : k/q ≤ n/q := Nat.div_le_div_right hkn
      have hd : n/q = b := congrArg Prod.snd (decode haq b)
      simpa [hd] using hh
    have hku : a < k%q := by
      by_contra! hlo
      apply hnot
      apply mem_image.mpr
      refine ⟨(k%q, k/q), mem_product.mpr ⟨(parity_mem _).mpr ⟨hlo, congrArg Prod.fst hc⟩,
        (parity_mem _).mpr ⟨hv, congrArg Prod.snd hc⟩⟩, Nat.mod_add_div k q⟩
    calc (n.choose k : ZMod p)
        = (n.choose (k%q+q*(k/q)) : ZMod p) := by rw [Nat.mod_add_div]
      _ = (a.choose (k%q) : ZMod p) * (b.choose (k/q) : ZMod p) :=
        choose_separated_digits _ _ _ _ _ haq (Nat.mod_lt _ hq)
      _ = 0 := by simp [Nat.choose_eq_zero_of_lt hku]
  calc (∑ k ∈ cell q n z, (n.choose k : ZMod p))
        = ∑ k ∈ G, (n.choose k : ZMod p) := (sum_subset hGc (fun _ => hz)).symm
    _ = ∑ x ∈ D, (n.choose (enc x) : ZMod p) := sum_image inj
    _ = ∑ x ∈ D, (a.choose x.1 : ZMod p) * (b.choose x.2 : ZMod p) := by
      apply sum_congr rfl
      intro x hx
      have hxa := ((parity_mem _).mp (mem_product.mp hx).1).1
      exact choose_separated_digits _ _ _ _ _ haq (lt_of_le_of_lt hxa haq)
    _ = (∑ u ∈ parityIndices a z.1, (a.choose u : ZMod p)) *
          ∑ v ∈ parityIndices b z.2, (b.choose v : ZMod p) := by
      rw [show D = parityIndices a z.1 ×ˢ parityIndices b z.2 from rfl, sum_product,
        sum_mul_sum]
    _ = (2:ZMod p)^(a-1) * 2^(b-1) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum, parity_weight a ha, parity_weight b hb]
      push_cast
      rfl
    _ = _ := product_quarter hp e a b ha hb

def Feasible (p n : ℕ) (w : ZMod p) : Prop :=
  ∃ F : ℕ → Bool × Bool, ∀ z : Bool × Bool,
    ∑ k ∈ (range (n+1)).filter (fun k => F k = z), (n.choose k : ZMod p) = w

private theorem digit_feasible {p : ℕ} [Fact p.Prime] (hp : 2 < p) (e n : ℕ)
    (hr : n % p^e ≠ 0) (hq : p^e ≤ n) : Feasible p n ((2:ZMod p)^(n-2)) := by
  have hpos : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨color (p^e), fun z => ?_⟩
  have ht := cell_quarter hp e (n % p^e) (n / p^e) (Nat.pos_of_ne_zero hr)
    (Nat.mod_lt _ hpos) (Nat.div_pos hq hpos) z
  simpa only [Nat.mod_add_div, cell] using ht

/-- For a row with a single nonzero digit group, compression along the
multiples of the base power preserves all modular color weights. -/
theorem compressed_weight {p : ℕ} [Fact p.Prime] (e c : ℕ) (f : ℕ → ZMod p) :
    ∑ k ∈ range (p^e*c+1), f k * ((p^e*c).choose k : ZMod p) =
      ∑ v ∈ range (c+1), f (p^e*v) * (c.choose v : ZMod p) := by
  let q := p^e
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  let G := (range (c+1)).image (q * ·)
  have hsub : G ⊆ range (q*c+1) := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left q
      (Nat.le_of_lt_succ (mem_range.mp hv))))
  have outside {k : ℕ} (hk : k ∈ range (q*c+1)) (hout : k ∉ G) :
      f k * ((q*c).choose k : ZMod p) = 0 := by
    have hk' : k ≤ q*c := Nat.le_of_lt_succ (mem_range.mp hk)
    have hv : k / q ≤ c := by
      have hh : k/q ≤ (q*c)/q := Nat.div_le_div_right hk'
      simpa [Nat.mul_div_cancel_left _ hq] using hh
    have hrem : k%q ≠ 0 := by
      intro he
      apply hout
      exact mem_image.mpr ⟨k/q, mem_range.mpr (Nat.lt_succ_of_le hv),
        by simpa [he] using Nat.mod_add_div k q⟩
    have hc := choose_separated_digits (p:=p) e 0 c (k%q) (k/q) hq (Nat.mod_lt _ hq)
    have hkd : k%q + p^e*(k/q) = k := Nat.mod_add_div k q
    simpa [hkd, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hrem)] using
      congrArg (fun t : ZMod p => f k * t) hc
  calc (∑ k ∈ range (q*c+1), f k * ((q*c).choose k : ZMod p))
        = ∑ k ∈ G, f k * ((q*c).choose k : ZMod p) := (sum_subset hsub (fun _ => outside)).symm
    _ = ∑ v ∈ range (c+1), f (q*v) * ((q*c).choose (q*v) : ZMod p) :=
      sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hq he)
    _ = _ := by
      apply sum_congr rfl
      intro v _
      have hc := choose_separated_digits (p:=p) e 0 c 0 v hq hq
      have hcv : ((q*c).choose (q*v) : ZMod p) = (c.choose v : ZMod p) := by
        simpa [q] using hc
      exact congrArg (fun t : ZMod p => f (q*v) * t) hcv

theorem single_digit_iff {p : ℕ} [Fact p.Prime] (e c : ℕ) (w : ZMod p) :
    Feasible p (p^e*c) w ↔ Feasible p c w := by
  let q := p^e
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have transfer (F : ℕ → Bool × Bool) (z : Bool × Bool) :
      ∑ k ∈ (range (q*c+1)).filter (fun k => F k = z), ((q*c).choose k : ZMod p) =
      ∑ v ∈ (range (c+1)).filter (fun v => F (q*v) = z), (c.choose v : ZMod p) := by
    simpa [sum_filter, ite_mul] using
      compressed_weight e c (fun k => if F k = z then (1 : ZMod p) else 0)
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨fun v => F (q*v), fun z => (transfer F z).symm.trans (hF z)⟩
  · rintro ⟨F, hF⟩
    refine ⟨fun k => F (k / q), fun z => ?_⟩
    rw [transfer]
    simpa [Nat.mul_div_cancel_left _ hq] using hF z

/-- Exact classification of the one-prime four-quarter test. If there are
lower nonzero digits, it always passes. With just the leading digit, the
test is precisely the test on that digit's row with the same residue. -/
theorem prime_test_iff {p : ℕ} [Fact p.Prime] (hp : 2 < p) (n : ℕ) (hn : 0 < n) :
    Feasible p n ((2:ZMod p)^(n-2)) ↔
      n % p^(Nat.log p n) ≠ 0 ∨
      Feasible p (n / p^(Nat.log p n)) ((2:ZMod p)^(n-2)) := by
  let e := Nat.log p n
  let q := p^e
  let w : ZMod p := 2^(n-2)
  change Feasible p n w ↔ n % q ≠ 0 ∨ Feasible p (n/q) w
  by_cases hr : n % q = 0
  · have he : q*(n/q) = n := by simpa [hr] using Nat.mod_add_div n q
    have hh := single_digit_iff e (n/q) w
    change Feasible p (q*(n/q)) w ↔ Feasible p (n/q) w at hh
    simpa [he, hr] using hh
  · exact iff_of_true (digit_feasible hp e n hr (Nat.pow_log_le_self p hn.ne')) (Or.inl hr)

/-- A prime that excludes quarters and is at most the row index must divide
that index. If the cofactor coprime to p is at least p, even that prime passes. -/
theorem cofactor_feasible {p : ℕ} [Fact p.Prime] (hp : 2 < p) (e c : ℕ)
    (hpc : ¬p ∣ c) (hc : p ≤ c) :
    Feasible p (p^e*c) ((2:ZMod p)^(p^e*c-2)) := by
  have hq : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
  apply digit_feasible hp (e+1)
  · intro h
    have hd := Nat.dvd_of_mod_eq_zero h
    rw [pow_succ] at hd
    exact hpc (Nat.dvd_of_mul_dvd_mul_left hq hd)
  · simpa [pow_succ] using Nat.mul_le_mul_left (p^e) hc

theorem prime_obstruction_divides {p n : ℕ} [Fact p.Prime] (hp : 2 < p) (hle : p ≤ n)
    (hf : ¬Feasible p n ((2:ZMod p)^(n-2))) : p ∣ n := by
  by_contra h
  apply hf
  apply digit_feasible hp 1 n
  · simpa only [pow_one] using (fun he => h (Nat.dvd_of_mod_eq_zero he))
  · simpa using hle

/-- If m has at least two distinct prime divisors, every sufficiently high
power of m passes every odd single-prime test up to the row index. The
coloring can depend on the prime. -/
theorem all_small_primes_on_powers {m u v : ℕ} (hm : 0 < m)
    (hu : u.Prime) (hv : v.Prime) (huv : u ≠ v) (hum : u ∣ m) (hvm : v ∣ m)
    (j : ℕ) (hj : m ≤ j) {p : ℕ} [Fact p.Prime] (hp : 2 < p) (hpj : p ≤ m^j) :
    Feasible p (m^j) ((2:ZMod p)^(m^j-2)) := by
  have pp : p.Prime := Fact.out
  by_cases hpm : p ∣ m
  · let e := m.factorization p
    let c := m / p^e
    have hprod : p^e*c = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have hcpos : 0 < c := Nat.ordCompl_pos p hm.ne'
    have hcp : ¬p ∣ c := Nat.not_dvd_ordCompl pp hm.ne'
    have hc : 2 ≤ c := by
      by_contra! h
      have h1 : c = 1 := by omega
      have hmPow : m = p^e := by simpa [h1] using hprod.symm
      rw [hmPow] at hum hvm
      have hur : u = p := (Nat.prime_dvd_prime_iff_eq hu pp).mp (hu.dvd_of_dvd_pow hum)
      have hvr : v = p := (Nat.prime_dvd_prime_iff_eq hv pp).mp (hv.dvd_of_dvd_pow hvm)
      exact huv (hur.trans hvr.symm)
    have hbig : p ≤ c^j := calc
      p ≤ m := Nat.le_of_dvd hm hpm
      _ ≤ j := hj
      _ ≤ 2^j := (Nat.lt_two_pow_self).le
      _ ≤ c^j := Nat.pow_le_pow_left hc j
    have hnj : p^(e*j)*c^j = m^j := by rw [pow_mul, ← mul_pow, hprod]
    have result := cofactor_feasible hp (e*j) (c^j) (fun h => hcp (pp.dvd_of_dvd_pow h)) hbig
    simpa only [hnj] using result
  · by_contra he
    exact hpm (pp.dvd_of_dvd_pow (prime_obstruction_divides hp hpj he))

def total (n : ℕ) (S : Finset ℕ) : ℕ := ∑ k ∈ S, n.choose k

def contract (q c : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range (c+1)).filter (fun v => q*v ∈ S)

private theorem total_le {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range (n+1)) :
    total n S ≤ 2^n := (sum_le_sum_of_subset hS).trans_eq (Nat.sum_range_choose n)

theorem contract_residue {p : ℕ} [Fact p.Prime] (e c : ℕ) (S : Finset ℕ)
    (hS : S ⊆ range (p^e*c+1)) :
    (total (p^e*c) S : ZMod p) = (total c (contract (p^e) c S) : ZMod p) := by
  have hfil : (range (p^e*c+1)).filter (· ∈ S) = S := by
    ext k
    exact mem_filter.trans ⟨And.right, fun hk => ⟨hS hk, hk⟩⟩
  have H := compressed_weight e c (fun k => if k ∈ S then (1:ZMod p) else 0)
  have hc : (∑ k ∈ (range (p^e*c+1)).filter (·∈S), ((p^e*c).choose k : ZMod p)) =
      ∑ v ∈ contract (p^e) c S, (c.choose v : ZMod p) := by
    simpa [sum_filter, contract, ite_mul] using H
  simpa [hfil, total] using hc

private theorem two_nz {p : ℕ} (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

theorem quarter_residue {p : ℕ} [Fact p.Prime] (hp : 2 < p) (e c : ℕ) (hc : 2 ≤ c) :
    (2:ZMod p)^(p^e*c-2) = 2^(c-2) := by
  have hq : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
  have hnc : c ≤ p^e*c := by simpa using Nat.mul_le_mul_right c hq
  apply mul_right_cancel₀ (pow_ne_zero 2 (two_nz hp))
  rw [← pow_add, ← pow_add, show p^e*c-2+2=p^e*c by omega,
      show c-2+2=c by omega, pow_mul, ZMod.pow_card_pow]

def TwoQuarters (n : ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ⊆ range (n+1) ∧ B ⊆ range (n+1) ∧ Disjoint A B ∧
    total n A = 2^(n-2) ∧ total n B = 2^(n-2)

/-- Any finite lower bound for the weights of seed subsets in the quarter
residue class gives an integer obstruction for the entire tower. -/
theorem no_two_quarters_of_seed {p c : ℕ} [Fact p.Prime] (hp : 2 < p) (hc : 2 ≤ c)
    (hseed : ∀ S ⊆ range (c+1), (total c S : ZMod p) = (2:ZMod p)^(c-2) →
      2^(c-1) < total c S) (e : ℕ) : ¬TwoQuarters (p^e*c) := by
  rintro ⟨A, B, hA, hB, hd, wa, wb⟩
  let q := p^e
  have big (S : Finset ℕ) (hs : S ⊆ range (q*c+1)) (hw : total (q*c) S = 2^(q*c-2)) :
      2^(c-1) < total c (contract q c S) := by
    apply hseed (contract q c S) (filter_subset _ _)
    calc (total c (contract q c S) : ZMod p) = (total (q*c) S : ZMod p) :=
           (contract_residue e c S hs).symm
         _ = (2:ZMod p)^(q*c-2) := by rw [hw]; push_cast; rfl
         _ = _ := quarter_residue hp e c hc
  have hdis : Disjoint (contract q c A) (contract q c B) := by
    exact disjoint_left.mpr (fun _ h1 h2 => disjoint_left.mp hd
      (mem_filter.mp h1).2 (mem_filter.mp h2).2)
  have bound : total c (contract q c A ∪ contract q c B) ≤ 2^c :=
    total_le (union_subset (filter_subset _ _) (filter_subset _ _))
  have hsum : total c (contract q c A ∪ contract q c B) =
      total c (contract q c A) + total c (contract q c B) := sum_union hdis
  have hdub : 2^c = 2^(c-1)*2 := by
    calc 2^c = 2^(c-1+1) := congrArg (2^·) (by omega)
         _ = _ := pow_succ _ _
  rw [hsum, hdub] at bound
  have := big A hA wa
  have := big B hB wb
  omega

/-- If the seed has no single exact quarter, the prime threshold for
excluding two exact quarters on every lift drops to one quarter of its mass. -/
theorem quarter_free_lifts {p c : ℕ} [Fact p.Prime] (hp : 2 < p) (hc : 2 ≤ c)
    (hlarge : 2^(c-2) < p) (hseed : ∀ S ⊆ range (c+1), total c S ≠ 2^(c-2))
    (e : ℕ) : ¬TwoQuarters (p^e*c) := by
  apply no_two_quarters_of_seed hp hc _ e
  intro S hS he
  let Q := 2^(c-2)
  let t := total c S
  change Q < p at hlarge
  have hmod : t % p = Q := by
    have hz : (t : ZMod p) = (Q : ZMod p) := by simpa [Q,t] using he
    simpa only [Nat.mod_eq_of_lt hlarge] using (ZMod.natCast_eq_natCast_iff' t Q p).mp hz
  have hrepr := Nat.mod_add_div t p
  rw [hmod] at hrepr
  have htQ : t ≠ Q := hseed S hS
  have hmult : 0 < t/p := Nat.pos_of_ne_zero (by
    intro hzero
    rw [hzero, mul_zero, add_zero] at hrepr
    exact htQ hrepr.symm)
  have hmin : p ≤ p*(t/p) := by simpa using Nat.mul_le_mul_left p hmult
  have heq : 2^(c-1) = Q*2 := by
    change 2^(c-1) = 2^(c-2)*2
    rw [←pow_succ, show c-2+1=c-1 by omega]
  change 2^(c-1) < t
  omega

/-- For q >= 5 prime the entire q-power seed row has no integer subset of
quarter weight, even when the subset uses both ends. -/
theorem prime_power_no_quarter {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (k : ℕ) (hk : 2 ≤ q^k)
    (S : Finset ℕ) (hS : S ⊆ range (q^k+1)) : total (q^k) S ≠ 2^(q^k-2) := by
  intro hQ
  let T := contract (q^k) 1 S
  have ht : total 1 T ≤ 2 := by simpa using (total_le (filter_subset _ _) : total 1 T ≤ 2^1)
  have hc : (total (q^k) S : ZMod q) = (total 1 T : ZMod q) := by
    simpa [T] using (contract_residue k 1 S (by simpa using hS) :
      (total (q^k*1) S : ZMod q) = _)
  rw [hQ, Nat.cast_pow, Nat.cast_ofNat] at hc
  have h2 : (2 : ZMod q) ≠ 0 := two_nz (by omega)
  have hUnit : (2:ZMod q)*(total 1 T : ZMod q) = 1 := by
    apply mul_left_cancel₀ h2
    rw [← hc, mul_one]
    calc (2:ZMod q)*(2*2^(q^k-2)) = 2^(q^k-2)*2^2 := by ring
         _ = 2^(q^k) := by rw [← pow_add, show q^k-2+2=q^k by omega]
         _ = 2 := ZMod.pow_card_pow 2
  have heq : ((2*total 1 T : ℕ) : ZMod q) = ((1:ℕ):ZMod q) := by simpa using hUnit
  have hsmall : 2*total 1 T < q := by omega
  have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
  rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt (by omega : 1 < q)] at he
  omega

theorem two_prime_power_no_two_quarters {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 5 ≤ q) (k : ℕ) (hk : 2 ≤ q^k) (hlarge : 2^(q^k-2) < p)
    (e : ℕ) : ¬TwoQuarters (p^e*q^k) :=
  quarter_free_lifts hp hk hlarge (prime_power_no_quarter hq k hk) e

private theorem extract_power {α : Type*} [DecidableEq α] (w : α → ℕ) (k : ℕ)
    (I : Finset α) (hw : ∀ x ∈ I, ∃ e ≤ k, w x = 2^e) (hI : 2^k ≤ ∑ x ∈ I, w x) :
    ∃ J ⊆ I, ∑ x ∈ J, w x = 2^k := by
  induction k generalizing I with
  | zero =>
    have hne : I.Nonempty := by
      by_contra! he
      simp [he] at hI
    obtain ⟨x, hx⟩ := hne
    obtain ⟨e, he, h⟩ := hw x hx
    exact ⟨{x}, singleton_subset_iff.mpr hx, by simp_all⟩
  | succ k ih =>
    by_cases hit : ∃ x ∈ I, w x = 2^(k+1)
    · obtain ⟨x, hx, hh⟩ := hit
      exact ⟨{x}, singleton_subset_iff.mpr hx, by simpa using hh⟩
    · have small : ∀ x ∈ I, ∃ e ≤ k, w x = 2^e := by
        intro x hx
        obtain ⟨e, he, h⟩ := hw x hx
        have hn : e ≠ k+1 := fun heq => hit ⟨x, hx, heq ▸ h⟩
        exact ⟨e, by omega, h⟩
      rw [pow_succ] at hI
      obtain ⟨A, hA, hwa⟩ := ih I small (by omega)
      have rest := sum_sdiff (f:=w) hA
      obtain ⟨B, hB, hwb⟩ := ih (I \ A) (fun x h => small x (mem_sdiff.mp h).1) (by omega)
      refine ⟨A ∪ B, union_subset hA (hB.trans sdiff_subset), ?_⟩
      rw [sum_union (disjoint_sdiff.mono_right hB), hwa, hwb, pow_succ]
      omega

private theorem term_lt_mass {α : Type*} [DecidableEq α] (w : α → ℕ) {I : Finset α}
    (hc : 1 < I.card) (hpos : ∀ x ∈ I, 0 < w x) {x : α} (hx : x ∈ I) :
    w x < ∑ z ∈ I, w z := by
  have he : (I.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  obtain ⟨y, hy⟩ := he
  have hY := hpos y (mem_erase.mp hy).2
  have hle : w y ≤ ∑ z ∈ I.erase x, w z := single_le_sum (fun i _ => Nat.zero_le (w i)) hy
  have hh := sum_erase_add I w hx
  omega

/-- A dyadic partition with three or more parts contains two disjoint unions
of parts of weight one quarter. The proof uses binary subdivision. -/
theorem two_quarters_of_partition {n : ℕ} (hn : 2 ≤ n) (P : Finpartition (range (n+1)))
    (hw : ∀ s ∈ P.parts, ∃ e : ℕ, total n s = 2^e) (hcard : 3 ≤ P.parts.card) :
    TwoQuarters n := by
  classical
  let k := n-2
  let w := total n
  have hn' : n = k+2 := by dsimp [k]; omega
  have mass (I : Finset (Finset ℕ)) (hI : I ⊆ P.parts) :
      total n (I.biUnion id) = ∑ s ∈ I, w s :=
    sum_biUnion (fun _ hx _ hy hd => P.disjoint (hI hx) (hI hy) hd)
  have Hmass := mass P.parts (fun _ hx => hx)
  rw [P.biUnion_parts] at Hmass
  have hTot : ∑ s ∈ P.parts, w s = 2^(k+2) := by
    calc _ = total n (range (n+1)) := Hmass.symm
         _ = 2^n := Nat.sum_range_choose n
         _ = _ := congrArg (2^·) hn'
  have pos : ∀ s ∈ P.parts, 0 < w s := by
    intro s hs
    obtain ⟨e, he⟩ := hw s hs
    change 0 < total n s
    rw [he]
    exact pow_pos (by decide) _
  obtain ⟨I, his, small, hi⟩ : ∃ I ⊆ P.parts,
      (∀ s ∈ I, ∃ e ≤ k, w s = 2^e) ∧ 2^(k+1) ≤ ∑ s ∈ I, w s := by
    by_cases h : ∃ s ∈ P.parts, w s = 2^(k+1)
    · obtain ⟨s, hs, he⟩ := h
      let I := P.parts.erase s
      have hsum := sum_erase_add P.parts w hs
      rw [he, hTot, pow_succ (2:ℕ) (k+1)] at hsum
      have hI : ∑ t ∈ I, w t = 2^(k+1) := by dsimp [I]; omega
      have hIc : 1 < I.card := by dsimp [I]; rw [card_erase_of_mem hs]; omega
      refine ⟨I, erase_subset _ _, ?_, hI.ge⟩
      intro t ht
      obtain ⟨e, he'⟩ := hw t (mem_erase.mp ht).2
      have hlt := term_lt_mass w hIc (fun x hx => pos x (mem_erase.mp hx).2) ht
      change w t = 2^e at he'
      rw [hI, he'] at hlt
      exact ⟨e, Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt), he'⟩
    · refine ⟨P.parts, fun _ h => h, ?_, by rw [hTot, pow_succ (2:ℕ) (k+1)]; omega⟩
      intro t ht
      obtain ⟨e, he⟩ := hw t ht
      have hlt := term_lt_mass w (by omega : 1 < P.parts.card) pos ht
      change w t = 2^e at he
      rw [hTot, he] at hlt
      have he' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      have hne : e ≠ k+1 := fun hh => h ⟨t, ht, hh ▸ he⟩
      exact ⟨e, by omega, he⟩
  rw [pow_succ] at hi
  obtain ⟨A, hA, wa⟩ := extract_power w k I small (by omega)
  have hsum := sum_sdiff (f:=w) hA
  obtain ⟨B, hB, wb⟩ := extract_power w k (I \ A) (fun s h => small s (mem_sdiff.mp h).1)
    (by omega)
  have hAP : A ⊆ P.parts := hA.trans his
  have hBP : B ⊆ P.parts := hB.trans (sdiff_subset.trans his)
  have subset_row (J : Finset (Finset ℕ)) (hJ : J ⊆ P.parts) : J.biUnion id ⊆ range (n+1) := by
    intro x hx
    obtain ⟨s, hs, hx⟩ := mem_biUnion.mp hx
    exact P.subset (hJ hs) hx
  refine ⟨A.biUnion id, B.biUnion id, subset_row A hAP, subset_row B hBP, ?_,
    (mass _ hAP).trans wa, (mass _ hBP).trans wb⟩
  apply disjoint_left.mpr
  intro x h1 h2
  obtain ⟨s, hs, hx⟩ := mem_biUnion.mp h1
  obtain ⟨t, ht, hx'⟩ := mem_biUnion.mp h2
  have hst : s ≠ t := fun eq => (mem_sdiff.mp (hB ht)).2 (eq ▸ hs)
  exact disjoint_left.mp (P.disjoint (hAP hs) (hBP ht) hst) hx hx'

theorem two_prime_tower_partition_bound {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 5 ≤ q) (k : ℕ) (hk : 2 ≤ q^k) (hlarge : 2^(q^k-2) < p)
    (e : ℕ) (P : Finpartition (range (p^e*q^k+1)))
    (hP : ∀ s ∈ P.parts, ∃ t : ℕ, total (p^e*q^k) s = 2^t) :
    P.parts.card ≤ 2 := by
  have hpos : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
  have hnc : q^k ≤ p^e*q^k := by simpa using Nat.mul_le_mul_right (q^k) hpos
  by_contra! h
  exact two_prime_power_no_two_quarters hp hq k hk hlarge e
    (two_quarters_of_partition (by omega) P hP h)

private theorem seed_residue {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (k : ℕ) (hk : 2 ≤ q^k) :
    (2:ZMod q)^(q^k-2) = (((q+1)/2 : ℕ) : ZMod q) := by
  have h2 : (2:ZMod q) ≠ 0 := two_nz (by omega)
  obtain ⟨l, hol⟩ := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have hhalf : 2*((q+1)/2)=q+1 := by omega
  have rhs : (2:ZMod q)*(((q+1)/2 : ℕ) : ZMod q) = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod q)) hhalf
    simpa using h
  apply mul_left_cancel₀ h2
  rw [rhs]
  apply mul_left_cancel₀ h2
  calc (2:ZMod q)*(2*2^(q^k-2)) = 2^(q^k-2)*2^2 := by ring
       _ = 2^(q^k) := by rw [← pow_add, show q^k-2+2=q^k by omega]
       _ = 2*1 := by rw [ZMod.pow_card_pow, mul_one]

private theorem below_half_impossible {p q t Q r : ℕ} (hq : 5 ≤ q) (hr : r ≤ 2)
    (hhalf : 2*((q+1)/2)=q+1) (htp : t ≡ Q [MOD p])
    (hQq : (Q:ZMod q) = (((q+1)/2 : ℕ):ZMod q)) (htr : (t:ZMod q) = (r:ZMod q))
    (hsign : (p:ZMod q) = 1 ∨ (p:ZMod q) = -1)
    (hlarge : 2*Q < (q-3)*p) : 2*Q < t := by
  by_contra! hsmall
  have hZ : (Q:ℤ) ≡ (t:ℤ) [ZMOD (p:ℤ)] := Int.natCast_modEq_iff.mpr htp.symm
  obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp hZ
  have hrepr : (t:ℤ) = Q + (p:ℤ)*j := by linarith
  have hcast := congrArg (fun x : ℤ => (x:ZMod q)) hrepr
  push_cast at hcast
  let h := (q+1)/2
  have hH : 2*(h:ℤ) = (q:ℤ)+1 := by exact_mod_cast hhalf
  have hsm : (t:ℤ) ≤ 2*(Q:ℤ) := by exact_mod_cast hsmall
  have hsz : 2*(Q:ℤ) < ((q:ℤ)-3)*(p:ℤ) := by
    zify [show 3 ≤ q by omega] at hlarge
    exact hlarge
  have hlo : -(q:ℤ)+3 < 2*j := by
    by_contra! hbad
    have hm := mul_le_mul_of_nonneg_right hbad (Int.natCast_nonneg p)
    nlinarith [Int.natCast_nonneg t]
  have hhi : 2*j < (q:ℤ)-3 := by
    by_contra! hbad
    have hm := mul_le_mul_of_nonneg_right hbad (Int.natCast_nonneg p)
    nlinarith
  have impossible (s : ℤ) (hl : -(q:ℤ)+3 < 2*s) (hu : 2*s < (q:ℤ)-3)
      (hh : (h:ZMod q)+(s:ZMod q) = (r:ZMod q)) : False := by
    have hmod : (h:ℤ)+s ≡ (r:ℤ) [ZMOD (q:ℤ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using hh)
    change ((h:ℤ)+s) % (q:ℤ) = (r:ℤ) % (q:ℤ) at hmod
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    omega
  rcases hsign with hplus | hminus
  · apply impossible j hlo hhi
    simpa [h, hQq, hplus] using hcast.symm.trans htr
  · apply impossible (-j) (by omega) (by omega)
    simpa [h, hQq, hminus] using hcast.symm.trans htr

/-- For p congruent to ±1 modulo the seed prime q, the bound
2^(q^k-1) < (q-3)*p suffices. This yields additional towers with p
strictly smaller than one quarter of the seed's total mass. -/
theorem signed_prime_partition_bound {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 2 < p) (hq : 5 ≤ q) (k : ℕ) (hk : 2 ≤ q^k)
    (hsign : (p:ZMod q) = 1 ∨ (p:ZMod q) = -1)
    (hlarge : 2*2^(q^k-2) < (q-3)*p)
    (e : ℕ) (P : Finpartition (range (p^e*q^k+1)))
    (hP : ∀ s ∈ P.parts, ∃ t : ℕ, total (p^e*q^k) s = 2^t) :
    P.parts.card ≤ 2 := by
  have hpos : 0 < p^e := pow_pos (Fact.out : p.Prime).pos _
  have hnc : q^k ≤ p^e*q^k := by simpa using Nat.mul_le_mul_right (q^k) hpos
  by_contra! hbad
  have hTwo := two_quarters_of_partition (by omega) P hP hbad
  apply (no_two_quarters_of_seed hp hk _ e) hTwo
  intro S hS he
  let r := total 1 (contract (q^k) 1 S)
  have hr : r ≤ 2 := by simpa using
    (total_le (filter_subset _ _) : total 1 (contract (q^k) 1 S) ≤ 2^1)
  have htr : (total (q^k) S : ZMod q) = (r:ZMod q) := by
    simpa [r] using (contract_residue k 1 S (by simpa using hS) :
      (total (q^k*1) S : ZMod q) = _)
  have htp : total (q^k) S ≡ 2^(q^k-2) [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using he)
  obtain ⟨l, hol⟩ := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have hh : 2*((q+1)/2)=q+1 := by omega
  have hres : ((2^(q^k-2):ℕ):ZMod q) = (((q+1)/2:ℕ):ZMod q) := by
    simpa using seed_residue hq k hk
  have hh' := below_half_impossible hq hr hh htp hres htr hsign hlarge
  have hd : 2^(q^k-1) = 2*2^(q^k-2) := by
    rw [←pow_succ', show q^k-2+1=q^k-1 by omega]
  rwa [hd]

/-- In row 7*29^e the lifting prime 29 is below the seed quarter 32. -/
theorem seven_times_pow_29 (e : ℕ) (P : Finpartition (range (29^e*7+1)))
    (hP : ∀ s ∈ P.parts, ∃ t : ℕ, total (29^e*7) s = 2^t) : P.parts.card ≤ 2 := by
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact signed_prime_partition_bound (p:=29) (q:=7) (by decide) (by decide) 1
    (by decide) (Or.inl (by decide)) (by decide) e P hP

/-- In row 11*131^e the lifting prime 131 is below the seed quarter 512. -/
theorem eleven_times_pow_131 (e : ℕ) (P : Finpartition (range (131^e*11+1)))
    (hP : ∀ s ∈ P.parts, ∃ t : ℕ, total (131^e*11) s = 2^t) : P.parts.card ≤ 2 := by
  let _ : Fact (Nat.Prime 131) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact signed_prime_partition_bound (p:=131) (q:=11) (by decide) (by decide) 1
    (by decide) (Or.inr (by decide)) (by decide) e P hP

#print axioms cell_quarter
#print axioms prime_test_iff
#print axioms all_small_primes_on_powers
#print axioms two_prime_power_no_two_quarters
#print axioms two_prime_tower_partition_bound
#print axioms signed_prime_partition_bound
#print axioms seven_times_pow_29
#print axioms eleven_times_pow_131

end PascalLucasQuarters
