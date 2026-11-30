import Mathlib

/-!
# Baker–Davenport bounds for the Diophantine quintuple problem

He, Togbé and Ziegler use Lemma 26 of *There is no Diophantine quintuple*
(arXiv:1610.04020v2) to exclude large indices of simultaneous Pell recurrences.
The integer-distance estimate below works with any positive denominator once its
margin has been certified. The logarithmic form gives the cutoff used in the paper.
-/

namespace DiophantineQuintuple.BakerDavenport

open Real Finset

noncomputable def nearInt (x : ℝ) : ℝ := |x - (round x : ℤ)|

theorem margin_bound (κ μ : ℝ) (q J M : ℕ) (K : ℤ) (hJM : J ≤ M) :
    nearInt (μ*q) - (M:ℝ)*nearInt (κ*q) ≤ (q:ℝ)*|(J:ℝ)*κ - K + μ| := by
  let p : ℤ := round (κ*q)
  have hm (x : ℝ) : 0 ≤ nearInt x := abs_nonneg _
  have hint := round_le (μ*(q:ℝ)) ((q:ℤ)*K - (J:ℤ)*p)
  have hid : μ*(q:ℝ) - ((↑((q:ℤ)*K - (J:ℤ)*p)):ℝ) =
      (q:ℝ)*((J:ℝ)*κ - K + μ) + -((J:ℝ)*(κ*q - p)) := by
    push_cast
    ring
  have hsum : nearInt (μ*q) ≤ (q:ℝ)*|(J:ℝ)*κ - K + μ| + (J:ℝ)*nearInt (κ*q) := by
    change |μ*(q:ℝ) - (round (μ*(q:ℝ)):ℤ)| ≤ _
    rw [hid] at hint
    refine hint.trans ((abs_add_le _ _).trans_eq ?_)
    simp [abs_mul, nearInt, p]
  have hM := mul_le_mul_of_nonneg_right (show (J:ℝ) ≤ M by exact_mod_cast hJM) (hm (κ*q))
  linarith

/-- A gap around every integer follows from one interval between consecutive integers. -/
theorem gap_of_interval {x d : ℝ} (t : ℤ)
    (hlo : (t:ℝ)+d ≤ x) (hhi : x ≤ (t:ℝ)+1-d) : d ≤ nearInt x := by
  by_cases h : round x ≤ t
  · have hr : (round x:ℝ) ≤ t := by exact_mod_cast h
    exact le_trans (by linarith : d ≤ x - (round x:ℝ)) (le_abs_self _)
  · have hr : t+1 ≤ round x := by omega
    have hr' : (t:ℝ)+1 ≤ (round x:ℝ) := by exact_mod_cast hr
    exact le_trans (by linarith : d ≤ -(x - (round x:ℝ))) (neg_le_abs _)

/-- With a certified margin, a single integer power comparison excludes all larger indices. -/
theorem exclude_from_power {κ μ A B d τ : ℝ} {q J M L : ℕ} {K t p : ℤ}
    (hq : 0 < q) (hJM : J ≤ M) (hLJ : L ≤ J) (hB : 1 ≤ B)
    (hlo : (t:ℝ)+d ≤ μ*q) (hhi : μ*q ≤ (t:ℝ)+1-d)
    (herr : |κ*q-p| ≤ τ) (hmargin : 0 ≤ d-(M:ℝ)*τ)
    (hcut : A*(q:ℝ) ≤ (d-(M:ℝ)*τ)*B^L) :
    ¬ (|(J:ℝ)*κ-K+μ| < A/B^J) := by
  intro hsmall
  have hm := margin_bound κ μ q J M K hJM
  have hu : nearInt (κ*q) ≤ τ := (round_le _ p).trans herr
  have hd := gap_of_interval t hlo hhi
  have ge : d - (M:ℝ)*τ ≤ (q:ℝ)*|(J:ℝ)*κ-K+μ| := by
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg M)]
  have grow : B^L ≤ B^J := pow_le_pow_right₀ hB hLJ
  have hR : 0 < B^J := pow_pos (by linarith) _
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hpos := mul_lt_mul_of_pos_left ((lt_div_iff₀ hR).mp hsmall) hqR
  have hlow := mul_le_mul_of_nonneg_right ge hR.le
  have hg := mul_le_mul_of_nonneg_left grow hmargin
  nlinarith only [hcut,hpos,hlow,hg]

/-- The logarithmic cutoff in Lemma 26, with the Pell index natural and the second integer free. -/
theorem logarithmic_cutoff {κ μ A B : ℝ} {q J M : ℕ} {K : ℤ}
    (hq : 0 < q) (hA : 0 < A) (hB : 1 < B) (hJM : J ≤ M)
    (heta : 0 < nearInt (μ*q) - (M:ℝ)*nearInt (κ*q))
    (hJ : log (A*q/(nearInt (μ*q)-(M:ℝ)*nearInt (κ*q))) / log B ≤ J) :
    ¬ (0 < (J:ℝ)*κ-K+μ ∧ (J:ℝ)*κ-K+μ < A/B^J) := by
  rintro ⟨hpos,hsmall⟩
  let eta := nearInt (μ*q)-(M:ℝ)*nearInt (κ*q)
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hB0 := lt_trans zero_lt_one hB
  have hloge : log (A*q/eta) ≤ log (B^J) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ (log_pos hB)).mp hJ
  have hpow := (Real.log_le_log_iff (div_pos (mul_pos hA hqR) heta) (pow_pos hB0 J)).1 hloge
  have hc := (div_le_iff₀ heta).1 hpow
  have hlow := margin_bound κ μ q J M K hJM
  rw [abs_of_pos hpos] at hlow
  change eta ≤ _ at hlow
  have hhigh := mul_lt_mul_of_pos_left ((lt_div_iff₀ (pow_pos hB0 J)).mp hsmall) hqR
  have hh := mul_le_mul_of_nonneg_right hlow (pow_nonneg hB0.le J)
  nlinarith only [hc, hh, hhigh]

/-- Rational partial sum for the atanh expansion of half the logarithm. -/
private def logSumQ (t : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, t^(2*i+1)/(2*(i:ℚ)+1)

private theorem coe_logSumQ (t : ℚ) (n : ℕ) :
    ((logSumQ t n : ℚ):ℝ) = ∑ i ∈ Finset.range n, (t:ℝ)^(2*i+1)/(2*(i:ℝ)+1) := by
  simp [logSumQ]

/-- A pair of rational atanh expansions bounds a real logarithm. All certificate
hypotheses besides the enclosure of x are rational arithmetic. -/
private theorem certified_log {x : ℝ} (lo hi t u L U : ℚ) (n k : ℕ)
    (hlo : (lo:ℝ) ≤ x) (hhi : x ≤ (hi:ℝ))
    (cert : 0 ≤ t ∧ t < 1 ∧ 0 ≤ u ∧ u < 1 ∧
      ((1+t)/(1-t))^k ≤ lo ∧ hi ≤ ((1+u)/(1-u))^k ∧
      L ≤ 2*(k:ℚ)*logSumQ t n ∧
      2*(k:ℚ)*(logSumQ u n + u^(2*n+1)/(1-u^2)) ≤ U) :
    (L:ℝ) ≤ log x ∧ log x ≤ (U:ℝ) := by
  obtain ⟨ht0,ht1,hu0,hu1,hl,hh,hs,hS⟩ := cert
  have t0 : (0:ℝ) ≤ t := by exact_mod_cast ht0
  have t1 : (t:ℝ) < 1 := by exact_mod_cast ht1
  have u0 : (0:ℝ) ≤ u := by exact_mod_cast hu0
  have u1 : (u:ℝ) < 1 := by exact_mod_cast hu1
  have tf : 0 < (1+(t:ℝ))/(1-t) := div_pos (by linarith) (by linarith)
  have uf : 0 < (1+(u:ℝ))/(1-u) := div_pos (by linarith) (by linarith)
  have low : ((1+(t:ℝ))/(1-t))^k ≤ x := (show _ ≤ (lo:ℝ) by exact_mod_cast hl).trans hlo
  have upp : x ≤ ((1+(u:ℝ))/(1-u))^k := hhi.trans (by exact_mod_cast hh)
  have xpos := lt_of_lt_of_le (pow_pos tf k) low
  have left := log_le_log (pow_pos tf k) low
  have right := log_le_log xpos upp
  rw [log_pow] at left right
  have pl := Real.sum_range_le_log_div t0 t1 n
  have pu := Real.log_div_le_sum_range_add u0 u1 n
  rw [← coe_logSumQ] at pl pu
  have gl : (L:ℝ) ≤ 2*(k:ℝ)*(logSumQ t n:ℝ) := by exact_mod_cast hs
  have gu : 2*(k:ℝ)*((logSumQ u n:ℝ)+(u:ℝ)^(2*n+1)/(1-u^2)) ≤ (U:ℝ) := by exact_mod_cast hS
  have kl := mul_le_mul_of_nonneg_left pl (Nat.cast_nonneg (α := ℝ) k)
  have ku := mul_le_mul_of_nonneg_left pu (Nat.cast_nonneg (α := ℝ) k)
  constructor <;> linarith

private theorem certified_sqrt {n l u : ℚ} (hn : 0 ≤ n)
    (cert : 0 ≤ l ∧ 0 ≤ u ∧ l^2 ≤ n ∧ n ≤ u^2) :
    (l:ℝ) ≤ sqrt (n:ℝ) ∧ sqrt (n:ℝ) ≤ (u:ℝ) := by
  obtain ⟨h1,h2,h3,h4⟩ := cert
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ n by exact_mod_cast hn)
  have non := Real.sqrt_nonneg (n:ℝ)
  have ll : (l:ℝ)^2 ≤ n := by exact_mod_cast h3
  have uu : (n:ℝ) ≤ (u:ℝ)^2 := by exact_mod_cast h4
  have up : (0:ℝ) ≤ u := by exact_mod_cast h2
  constructor <;> nlinarith


/-- Convert rational interval bounds for the two real parameters into the four
integer-distance inequalities used by a Baker–Davenport certificate. -/
theorem rational_margin {κ μ : ℝ} (q : ℕ) (p t : ℤ)
    (kl ku ml mu d τ : ℚ)
    (hk : (kl:ℝ) ≤ κ ∧ κ ≤ (ku:ℝ)) (hm : (ml:ℝ) ≤ μ ∧ μ ≤ (mu:ℝ))
    (cert : (t:ℚ)+d ≤ ml*q ∧ mu*q ≤ (t:ℚ)+1-d ∧
      -τ ≤ kl*q-p ∧ ku*q-p ≤ τ) :
    (t:ℝ)+(d:ℝ) ≤ μ*q ∧ μ*q ≤ (t:ℝ)+1-(d:ℝ) ∧ |κ*q-p| ≤ (τ:ℝ) := by
  obtain ⟨c1,c2,c3,c4⟩ := cert
  have q0 := Nat.cast_nonneg (α := ℝ) q
  refine ⟨?_,?_, abs_le.2 ⟨?_,?_⟩⟩
  · exact (show (t:ℝ)+(d:ℝ) ≤ (ml:ℝ)*q by exact_mod_cast c1).trans
      (mul_le_mul_of_nonneg_right hm.1 q0)
  · exact (mul_le_mul_of_nonneg_right hm.2 q0).trans (by exact_mod_cast c2)
  · have lo : -(τ:ℝ) ≤ (kl:ℝ)*q-p := by exact_mod_cast c3
    linarith [mul_le_mul_of_nonneg_right hk.1 q0]
  · have hi : (ku:ℝ)*q-p ≤ (τ:ℝ) := by exact_mod_cast c4
    linarith [mul_le_mul_of_nonneg_right hk.2 q0]

namespace Fermat

noncomputable def alpha : ℝ := 2 + sqrt 3
noncomputable def beta : ℝ := 3 + sqrt 8
noncomputable def gamma : ℝ := sqrt 8 * (1+sqrt 3) / (sqrt 3 * (1+sqrt 8))
noncomputable def kappa : ℝ := log alpha / log beta
noncomputable def mu : ℝ := log gamma / log beta

private def r3Lo : ℚ := 1732050807568877293527446341505872366942805253810 / 10^48
private def r3Hi : ℚ := 1732050807568877293527446341505872366942805253811 / 10^48
private def r8Lo : ℚ := 2828427124746190097603377448419396157139343750753 / 10^48
private def r8Hi : ℚ := 2828427124746190097603377448419396157139343750754 / 10^48
private def argAL : ℚ := 82124490137821535902251235110370030866224436155 / 10^48
private def argAU : ℚ := 82124490137821535902251235110370030866224436158 / 10^48
private def logAL : ℚ := 13169578969248167086250463473079684440269819 / 10^43
private def logAU : ℚ := 13169578969248167086250463473079684440269820 / 10^43
private def argBL : ℚ := 109728104493562163036165278565230547393399497222 / 10^48
private def argBU : ℚ := 109728104493562163036165278565230547393399497225 / 10^48
private def logBL : ℚ := 17627471740390860504652186499595846180563206 / 10^43
private def logBU : ℚ := 17627471740390860504652186499595846180563207 / 10^43
private def argCL : ℚ := 9563028390871097775269723514977331760065443762 / 10^48
private def argCU : ℚ := 9563028390871097775269723514977331760065443765 / 10^48
private def logCL : ℚ := 1530131187947181606670157990479180004846016 / 10^43
private def logCU : ℚ := 1530131187947181606670157990479180004846017 / 10^43

private def aLo : ℚ := 2 + r3Lo
private def aHi : ℚ := 2 + r3Hi
private def bLo : ℚ := 3 + r8Lo
private def bHi : ℚ := 3 + r8Hi
private def cLo : ℚ := r8Lo*(1+r3Lo)/(r3Hi*(1+r8Hi))
private def cHi : ℚ := r8Hi*(1+r3Hi)/(r3Lo*(1+r8Lo))

private theorem coeff_box {s t l u v w : ℝ} (hl : 0 < l) (hv : 0 < v)
    (hs : l ≤ s ∧ s ≤ u) (ht : v ≤ t ∧ t ≤ w) :
    v*(1+l)/(u*(1+w)) ≤ t*(1+s)/(s*(1+t)) ∧
    t*(1+s)/(s*(1+t)) ≤ w*(1+u)/(l*(1+v)) := by
  have hs0 := hl.trans_le hs.1
  have ht0 := hv.trans_le ht.1
  have hu := hs0.trans_le hs.2
  have hw := ht0.trans_le ht.2
  constructor <;> gcongr <;> first | positivity | exact hs.1 | exact hs.2 | exact ht.1 | exact ht.2

private theorem input_bounds :
    ((aLo:ℝ) ≤ alpha ∧ alpha ≤ (aHi:ℝ)) ∧
    ((bLo:ℝ) ≤ beta ∧ beta ≤ (bHi:ℝ)) ∧
    ((cLo:ℝ) ≤ gamma ∧ gamma ≤ (cHi:ℝ)) := by
  have h3 := certified_sqrt (l := r3Lo) (u := r3Hi) (n := 3) (by decide +kernel) (by decide +kernel)
  have h8 := certified_sqrt (l := r8Lo) (u := r8Hi) (n := 8) (by decide +kernel) (by decide +kernel)
  norm_num only [Rat.cast_ofNat] at h3 h8
  have low3 : (0:ℝ) < r3Lo := by exact_mod_cast (show (0:ℚ) < r3Lo by decide +kernel)
  have low8 : (0:ℝ) < r8Lo := by exact_mod_cast (show (0:ℚ) < r8Lo by decide +kernel)
  refine ⟨?_,?_,?_⟩
  · simp only [aLo,aHi,alpha,Rat.cast_add,Rat.cast_ofNat,add_le_add_iff_left]
    exact h3
  · simp only [bLo,bHi,beta,Rat.cast_add,Rat.cast_ofNat,add_le_add_iff_left]
    exact h8
  · simpa only [cLo,cHi,gamma,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_one]
      using coeff_box low3 low8 h3 h8

set_option maxHeartbeats 2000000 in
private theorem checked_logs :
    ((logAL:ℝ) ≤ log alpha ∧ log alpha ≤ (logAU:ℝ)) ∧
    ((logBL:ℝ) ≤ log beta ∧ log beta ≤ (logBU:ℝ)) ∧
    ((logCL:ℝ) ≤ log gamma ∧ log gamma ≤ (logCU:ℝ)) := by
  obtain ⟨ha,hb,hc⟩ := input_bounds
  exact ⟨certified_log aLo aHi argAL argAU logAL logAU 28 8 ha.1 ha.2 (by decide +kernel),
    certified_log bLo bHi argBL argBU logBL logBU 28 8 hb.1 hb.2 (by decide +kernel),
    certified_log cLo cHi argCL argCU logCL logCU 28 8 hc.1 hc.2 (by decide +kernel)⟩

/-- The Euler-triple row (a,b,c)=(1,3,8) from Section 8 of He–Togbé–Ziegler.
At the paper's full upper bound on the index, the Baker–Davenport inequality
already implies J ≤ 15. -/
theorem fermat_index_le_fifteen {J : ℕ} {K : ℤ}
    (hM : J ≤ 19000000000000000)
    (hpos : 0 < (J:ℝ)*kappa-K+mu)
    (hsmall : (J:ℝ)*kappa-K+mu < (1/log beta)/(alpha^2)^J) :
    J ≤ 15 := by
  by_contra! hlarge
  have hLJ : 16 ≤ J := by omega
  obtain ⟨ha,hb,hc⟩ := checked_logs
  have hbl : (1:ℝ) ≤ logBL := by exact_mod_cast (show (1:ℚ) ≤ logBL by decide +kernel)
  have bpos : (0:ℝ) < logBL := by linarith
  have blog : 0 < log beta := bpos.trans_le hb.1
  have al : (0:ℝ) ≤ logAL := by exact_mod_cast (show (0:ℚ) ≤ logAL by decide +kernel)
  have cl : (0:ℝ) ≤ logCL := by exact_mod_cast (show (0:ℚ) ≤ logCL by decide +kernel)
  have hk : ((logAL/logBU:ℚ):ℝ) ≤ kappa ∧ kappa ≤ ((logAU/logBL:ℚ):ℝ) := by
    simp only [Rat.cast_div, kappa]
    constructor
    · exact div_le_div₀ (al.trans ha.1) ha.1 blog hb.2
    · exact div_le_div₀ ((al.trans ha.1).trans ha.2) ha.2 bpos hb.1
  have hm : ((logCL/logBU:ℚ):ℝ) ≤ mu ∧ mu ≤ ((logCU/logBL:ℚ):ℝ) := by
    simp only [Rat.cast_div, mu]
    constructor
    · exact div_le_div₀ (cl.trans hc.1) hc.1 blog hb.2
    · exact div_le_div₀ ((cl.trans hc.1).trans hc.2) hc.2 bpos hb.1
  let q : ℕ := 189459051382284578
  let p : ℤ := 141545876536604118
  let t : ℤ := 16445761912337249
  let d : ℚ := 2/5
  let τ : ℚ := 1/500000000000000000
  obtain ⟨hlo,hhi,herr⟩ := rational_margin q p t _ _ _ _ d τ hk hm (by decide +kernel)
  have am : 37/10 ≤ alpha := (show (37:ℝ)/10 ≤ aLo by
    norm_num [aLo,r3Lo]).trans input_bounds.1.1
  have base : 13 ≤ alpha^2 := by nlinarith [sq_nonneg (alpha-37/10)]
  have eta : (0:ℝ) ≤ (d:ℝ)-19000000000000000*(τ:ℝ) := by norm_num [d,τ]
  have coeff : 1/log beta ≤ 1 := (div_le_one blog).2 (hbl.trans hb.1)
  have powBase : (13:ℝ)^16 ≤ (alpha^2)^16 := by gcongr
  have cutoff : (1/log beta)*(q:ℝ) ≤ ((d:ℝ)-19000000000000000*(τ:ℝ))*(alpha^2)^16 := by
    calc
      _ ≤ 1*(q:ℝ) := mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg q)
      _ ≤ ((d:ℝ)-19000000000000000*(τ:ℝ))*(13:ℝ)^16 := by norm_num [d,τ,q]
      _ ≤ _ := mul_le_mul_of_nonneg_left powBase eta
  have reject := exclude_from_power (K := K) (q := q) (M := 19000000000000000)
    (by decide +kernel) hM hLJ (show 1 ≤ alpha^2 by linarith) hlo hhi herr eta cutoff
  exact reject (by rwa [abs_of_pos hpos])

end Fermat

end DiophantineQuintuple.BakerDavenport
