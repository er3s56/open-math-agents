import OMAStatements.S_mo_433804

-- uses note #758461

/-!
# Rotating a marked great circle onto three prescribed great circles

The two variables giving the first contact trace a circle. In the clipped case,
the two branches for the second contact join at both ends of an interval.
The scalar construction follows the problem team's plan in desk note 758461.
M. Q. Rieck proved the nonconcurrent case in Related Problems in Spherical and Solid
Geometry (2023), Proposition 1.1. This proof handles concurrent circles and right gaps.
Source: https://ijgeometry.com/wp-content/uploads/2023/03/7.-117-124.pdf
-/

namespace RingPlacementIVT

open Set

def denominator (k L M : ℝ) : ℝ := L^2 + (k*M)^2

noncomputable def residual (k c D E A B C L M δ : ℝ) : ℝ :=
  D * (((c*L-δ*(k*M))/denominator k L M)*A +
       ((c*(k*M)+δ*L)/denominator k L M)*C) - E*(L*A+M*B)

private theorem zero_between {I : Set ℝ} (hI : IsPreconnected I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hxy : f x * f y ≤ 0) : ∃ t ∈ I, f t = 0 := by
  rcases mul_nonpos_iff.mp hxy with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact hI.intermediate_value hy hx hf ⟨h₂,h₁⟩
  · exact hI.intermediate_value hx hy hf ⟨h₁,h₂⟩

private theorem two_branch_zero {T : ℝ} (hT : 0 ≤ T) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (-T) T)) (hg : ContinuousOn g (Icc (-T) T))
    (hleft : f (-T) = g (-T))
    (hprod : (f 0 + g 0)*(f (-T)+f T) ≤ 0) :
    (∃ t ∈ Icc (-T) T, f t = 0) ∨ (∃ t ∈ Icc (-T) T, g t = 0) := by
  classical
  by_contra! h
  let I := Icc (-T) T
  have hL : -T ∈ I := ⟨le_rfl, by linarith⟩
  have hR : T ∈ I := ⟨by linarith, le_rfl⟩
  have h0 : 0 ∈ I := ⟨by linarith, hT⟩
  have sf (t : ℝ) (ht : t ∈ I) : 0 < f (-T) * f t := by
    by_contra! hp
    obtain ⟨u,hu,hz⟩ := zero_between isPreconnected_Icc hf hL ht hp
    exact h.1 u hu hz
  have sg : 0 < f (-T) * g 0 := by
    rw [hleft]
    by_contra! hp
    obtain ⟨u,hu,hz⟩ := zero_between isPreconnected_Icc hg hL h0 hp
    exact h.2 u hu hz
  obtain hl | hl := lt_or_ge (f (-T)) 0
  · have fz := neg_of_mul_pos_right (sf 0 h0) hl.le
    have gz := neg_of_mul_pos_right sg hl.le
    have fr := neg_of_mul_pos_right (sf T hR) hl.le
    exact (not_lt_of_ge hprod) (mul_pos_of_neg_of_neg (add_neg fz gz) (add_neg hl fr))
  · have fz := pos_of_mul_pos_right (sf 0 h0) hl
    have gz := pos_of_mul_pos_right sg hl
    have fr := pos_of_mul_pos_right (sf T hR) hl
    exact (not_lt_of_ge hprod) (mul_pos (add_pos fz gz) (add_pos_of_nonneg_of_pos hl fr))

private theorem residual_continuous {I : Set ℝ} {k c D E A B C : ℝ} {L M δ : ℝ → ℝ}
    (hL : ContinuousOn L I) (hM : ContinuousOn M I) (hδ : ContinuousOn δ I)
    (hQ : ∀ t ∈ I, denominator k (L t) (M t) ≠ 0) :
    ContinuousOn (fun t => residual k c D E A B C (L t) (M t) (δ t)) I := by
  unfold residual denominator at *
  fun_prop (disch := assumption)

private theorem global_branch {k c D E A B C : ℝ} (hc : 0 < c)
    (hk : k^2 ≤ 1) (hcK : c^2 ≤ k^2) :
    ∃ L M δ : ℝ, L^2+M^2=1 ∧ 0 < denominator k L M ∧
      δ^2=denominator k L M-c^2 ∧ residual k c D E A B C L M δ = 0 := by
  let I := Icc (-1 : ℝ) 1
  let M (t : ℝ) := Real.sqrt (1-t^2)
  let Q (t : ℝ) := denominator k t (M t)
  let δ (t : ℝ) := Real.sqrt (Q t-c^2)
  let f (t : ℝ) := residual k c D E A B C t (M t) (δ t)
  have hM (t : ℝ) (ht : t ∈ I) : (M t)^2 = 1-t^2 := by
    apply Real.sq_sqrt
    have h₁ : -1 ≤ t := ht.1
    have h₂ : t ≤ 1 := ht.2
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 1+t by linarith)]
  have hQ (t : ℝ) (ht : t ∈ I) : c^2 ≤ Q t := by
    have he : Q t = k^2 + (1-k^2)*t^2 := by
      dsimp [Q,denominator]
      rw [mul_pow,hM t ht]
      ring
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg t)]
  have hpos (t : ℝ) (ht : t ∈ I) : 0 < Q t := lt_of_lt_of_le (sq_pos_of_pos hc) (hQ t ht)
  have hf : ContinuousOn f I := by
    apply residual_continuous (L := id) (M := M) (δ := δ) continuousOn_id
    · dsimp [M]; fun_prop
    · dsimp [δ,Q,denominator,M]; fun_prop
    · exact fun t ht => (hpos t ht).ne'
  have hend : f (-1) = -f 1 := by
    simp [f,δ,Q,M,residual,denominator]
    ring
  obtain ⟨t,ht,he⟩ := zero_between isPreconnected_Icc hf
    (show (-1:ℝ) ∈ I by constructor <;> norm_num) (show (1:ℝ) ∈ I by constructor <;> norm_num)
    (show f (-1)*f 1 ≤ 0 by rw [hend]; nlinarith [sq_nonneg (f 1)])
  exact ⟨t, M t, δ t, by linarith [hM t ht], hpos t ht, Real.sq_sqrt (sub_nonneg.mpr (hQ t ht)), he⟩


private theorem clipped_branch {k c D E A B C : ℝ} (hc : 0 < c) (hc1 : c^2 < 1)
    (hkc : k^2 < c^2) (hm : D*c-E ≤ 0) (hp : 0 ≤ D/c-E) :
    ∃ L M δ : ℝ, L^2+M^2=1 ∧ 0 < denominator k L M ∧
      δ^2=denominator k L M-c^2 ∧ residual k c D E A B C L M δ = 0 := by
  let T := Real.sqrt ((1-c^2)/(1-k^2))
  let I := Icc (-T) T
  let L (t : ℝ) := Real.sqrt (1-t^2)
  let Q (t : ℝ) := denominator k (L t) t
  let δ (t : ℝ) := Real.sqrt (Q t-c^2)
  let f (t : ℝ) := residual k c D E A B C (L t) t (δ t)
  let g (t : ℝ) := residual k c D E A B C (L t) t (-δ t)
  have hd : 0 < 1-k^2 := by linarith
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have ht2 : T^2 = (1-c^2)/(1-k^2) := Real.sq_sqrt (div_nonneg (by linarith) hd.le)
  have hmul : T^2*(1-k^2) = 1-c^2 := (eq_div_iff hd.ne').mp ht2
  have ht1 : T^2 ≤ 1 := by rw [ht2]; exact (div_le_one hd).mpr (by linarith)
  have hLmem : -T ∈ I := ⟨le_rfl, by linarith⟩
  have hRmem : T ∈ I := ⟨by linarith, le_rfl⟩
  have htSq (t : ℝ) (ht : t ∈ I) : t^2 ≤ T^2 := by
    have ha : -T ≤ t := ht.1
    have hb : t ≤ T := ht.2
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ T+t by linarith)]
  have hLsq (t : ℝ) (ht : t ∈ I) : (L t)^2=1-t^2 :=
    Real.sq_sqrt (sub_nonneg.mpr ((htSq t ht).trans ht1))
  have qeq (t : ℝ) (ht : t ∈ I) : Q t = 1-(1-k^2)*t^2 := by
    dsimp [Q,denominator]
    rw [hLsq t ht, mul_pow]
    ring
  have qge (t : ℝ) (ht : t ∈ I) : c^2 ≤ Q t := by
    rw [qeq t ht]
    nlinarith only [hmul,mul_le_mul_of_nonneg_left (htSq t ht) hd.le]
  have qpos (t : ℝ) (ht : t ∈ I) : 0 < Q t := lt_of_lt_of_le (sq_pos_of_pos hc) (qge t ht)
  have hLc : Continuous L := by dsimp [L]; fun_prop
  have hdc : Continuous δ := by dsimp [δ,Q,denominator,L]; fun_prop
  have hf : ContinuousOn f I :=
    residual_continuous (M := id) hLc.continuousOn continuousOn_id hdc.continuousOn
      (fun t ht => (qpos t ht).ne')
  have hg : ContinuousOn g I :=
    residual_continuous (M := id) hLc.continuousOn continuousOn_id hdc.neg.continuousOn
      (fun t ht => (qpos t ht).ne')
  have qR : Q T = c^2 := by rw [qeq T hRmem]; linarith [mul_comm (T^2) (1-k^2)]
  have qL : Q (-T) = c^2 := by rw [qeq (-T) hLmem, neg_sq]; linarith [mul_comm (T^2) (1-k^2)]
  have dL : δ (-T) = 0 := by simp [δ,qL]
  have dR : δ T = 0 := by simp [δ,qR]
  have hleft : f (-T) = g (-T) := by simp [f,g,dL]
  have mid : f 0 + g 0 = 2*A*(D*c-E) := by
    simp [f,g,L,residual,denominator]
    ring
  have lneg : L (-T) = L T := by simp [L]
  have ends : f (-T)+f T = 2*L T*A*(D/c-E) := by
    change denominator k (L T) T = c^2 at qR
    change denominator k (L (-T)) (-T) = c^2 at qL
    rw [lneg] at qL
    simp only [f,dL,dR,residual,lneg,qR,qL]
    field_simp [hc.ne']
    ring
  have hlpos : 0 ≤ L T := Real.sqrt_nonneg _
  have prod : (f 0+g 0)*(f (-T)+f T) ≤ 0 := by
    rw [mid,ends]
    calc _ = (4*L T*A^2)*((D*c-E)*(D/c-E)) := by ring
         _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonpos_of_nonneg hm hp)
  rcases two_branch_zero hT f g hf hg hleft prod with ⟨t,ht,he⟩ | ⟨t,ht,he⟩
  · exact ⟨L t,t,δ t,by linarith [hLsq t ht],qpos t ht,Real.sq_sqrt (sub_nonneg.mpr (qge t ht)),he⟩
  · refine ⟨L t,t,-δ t,by linarith [hLsq t ht],qpos t ht,?_,he⟩
    rw [neg_sq]
    exact Real.sq_sqrt (sub_nonneg.mpr (qge t ht))

/-- The scalar constraint always has a zero under the angular sign conditions. -/
theorem scalar_zero (k c D E A B C : ℝ) (hk : k^2 ≤ 1) (hc : 0 < c)
    (hc1 : c^2 < 1) (hm : D*c-E ≤ 0) (hp : 0 ≤ D/c-E) :
    ∃ L M δ : ℝ, L^2+M^2=1 ∧ 0 < denominator k L M ∧
      δ^2=denominator k L M-c^2 ∧ residual k c D E A B C L M δ = 0 := by
  rcases le_or_gt (c^2) (k^2) with h | h
  · exact global_branch hc hk h
  · exact clipped_branch hc hc1 h hm hp

end RingPlacementIVT


namespace SphericalRing

open Matrix RingPlacementIVT

abbrev V := Fin 3 → ℝ

structure Axes (R G : V) (k : ℝ) where
  e : V
  r : V
  g : V
  ee : dotProduct e e = 1
  rr : dotProduct r r = 1
  gg : dotProduct g g = 1
  er : dotProduct e r = 0
  eg : dotProduct e g = 0
  rg : dotProduct r g = k
  redE : dotProduct R e = 0
  redR : dotProduct R r = 0
  greenE : dotProduct G e = 0
  greenG : dotProduct G g = 0

noncomputable def axes (R G : V) (hR : dotProduct R R = 1) (hG : dotProduct G G = 1)
    (h : |dotProduct R G| < 1) : Axes R G (dotProduct R G) := by
  let k := dotProduct R G
  let h₀ := Real.sqrt (1-k^2)
  let e := h₀⁻¹ • crossProduct R G
  have hk : k^2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 h
  have hsq : h₀^2=1-k^2 := Real.sq_sqrt (by linarith)
  have hp : 0 < h₀ := Real.sqrt_pos.mpr (by linarith)
  have hr : dotProduct R e = 0 := by simp [e,dotProduct_smul,dot_self_cross]
  have hg : dotProduct G e = 0 := by simp [e,dotProduct_smul,dot_cross_self]
  have ehr : dotProduct e R = 0 := (dotProduct_comm _ _).trans hr
  have ehg : dotProduct e G = 0 := (dotProduct_comm _ _).trans hg
  have he : dotProduct e e = 1 := by
    simp only [e,smul_dotProduct,dotProduct_smul,smul_eq_mul,cross_dot_cross,hR,hG,one_mul]
    rw [dotProduct_comm G R]
    change h₀⁻¹*(h₀⁻¹*(1-k*k))=1
    field_simp
    linarith [hsq]
  refine ⟨e,crossProduct R e,crossProduct G e,he,?_,?_,dot_cross_self _ _,dot_cross_self _ _,
    ?_,hr,dot_self_cross _ _,hg,dot_self_cross _ _⟩ <;>
    simp [cross_dot_cross,hR,hG,he,hr,hg,ehr,ehg]

def placement (R G B : V) (a b : ℝ) : Prop :=
  ∃ u w : V, dotProduct u u = 1 ∧ dotProduct w w = 1 ∧ dotProduct u w = 0 ∧
    dotProduct R u = 0 ∧ dotProduct G (Real.cos a • u + Real.sin a • w) = 0 ∧
    dotProduct B (Real.cos b • u + Real.sin b • w) = 0

private theorem coordinates {c L p δ Q : ℝ} (hQ : Q = L^2+p^2) (hq : 0 < Q)
    (hd : δ^2=Q-c^2) :
    ((c*L-δ*p)/Q)^2+((c*p+δ*L)/Q)^2=1 ∧
      L*((c*L-δ*p)/Q)+p*((c*p+δ*L)/Q)=c := by
  have he : (c*L-δ*p)^2+(c*p+δ*L)^2=(c^2+δ^2)*(L^2+p^2) := by ring
  have hs : c^2+δ^2=Q := by linarith
  constructor
  · rw [div_pow,div_pow,← add_div,he,hs,← hQ]
    field_simp
  · field_simp
    rw [hQ]
    ring

private theorem build_contacts {R G B : V} {k c D E : ℝ} (F : Axes R G k)
    {L M δ : ℝ} (hcircle : L^2+M^2=1) (hq : 0 < denominator k L M)
    (hd : δ^2=denominator k L M-c^2)
    (hz : residual k c D E (dotProduct B F.e) (dotProduct B F.r) (dotProduct B F.g) L M δ = 0) :
    ∃ X Y : V, dotProduct X X = 1 ∧ dotProduct Y Y = 1 ∧ dotProduct X Y = c ∧
      dotProduct R X = 0 ∧ dotProduct G Y = 0 ∧
      D * dotProduct B Y - E * dotProduct B X = 0 := by
  let Q := denominator k L M
  let P := (c*L-δ*(k*M))/Q
  let T := (c*(k*M)+δ*L)/Q
  obtain ⟨hPT,hLP⟩ := coordinates (Q := Q) (p := k*M) rfl hq hd
  change P^2+T^2=1 at hPT
  change L*P+(k*M)*T=c at hLP
  have re : dotProduct F.r F.e = 0 := (dotProduct_comm _ _).trans F.er
  have ge : dotProduct F.g F.e = 0 := (dotProduct_comm _ _).trans F.eg
  refine ⟨L • F.e+M • F.r, P • F.e+T • F.g, ?_,?_,?_,?_,?_,?_⟩
  · simp [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,F.ee,F.rr,F.er,re]
    nlinarith only [hcircle]
  · simp [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,F.ee,F.gg,F.eg,ge]
    nlinarith only [hPT]
  · simp [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,F.ee,F.eg,re,F.rg]
    linarith only [hLP]
  · simp [dotProduct_add,dotProduct_smul,F.redE,F.redR]
  · simp [dotProduct_add,dotProduct_smul,F.greenE,F.greenG]
  · simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul,RingPlacementIVT.residual,P,T,Q] using hz

private theorem contacts_to_frame {G B X Y : V} {c s D E c' s' : ℝ}
    (hs : 0 < s) (hsc : c^2+s^2=1) (hyc : D*c-E=c') (hys : D*s=s')
    (hX : dotProduct X X = 1) (hY : dotProduct Y Y = 1) (hXY : dotProduct X Y = c)
    (hg : dotProduct G Y = 0)
    (hb : D*dotProduct B Y-E*dotProduct B X=0) :
    ∃ W : V, dotProduct W W=1 ∧ dotProduct X W=0 ∧
      dotProduct G (c • X+s • W)=0 ∧ dotProduct B (c' • X+s' • W)=0 := by
  let W := s⁻¹ • (Y - c • X)
  have hYX : dotProduct Y X = c := (dotProduct_comm _ _).trans hXY
  refine ⟨W,?_,?_,?_,?_⟩
  · simp only [W,smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,
      smul_eq_mul,hX,hY,hYX,hXY,mul_one]
    field_simp
    linarith [hsc]
  · simp [W,dotProduct_smul,dotProduct_sub,hXY,hX]
  · simp only [W,dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul,hg]
    field_simp
    ring
  · simp only [W,dotProduct_add,dotProduct_smul,dotProduct_sub,smul_eq_mul,← hyc,← hys]
    field_simp
    linear_combination hb

theorem acute (R G B : V) (hR : dotProduct R R=1) (hG : dotProduct G G=1)
    (hRG : |dotProduct R G| < 1) (a b : ℝ) (ha : 0 < a) (ha' : a < Real.pi/2)
    (hab : a < b) (hb : b < Real.pi) (hba : b-a ≤ Real.pi/2) (hpb : Real.pi-b ≤ Real.pi/2) :
    placement R G B a b := by
  let k := dotProduct R G
  let c := Real.cos a
  let s := Real.sin a
  let D := Real.sin b / s
  let E := Real.sin (b-a) / s
  have hpi := Real.pi_pos
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith,ha'⟩
  have hsc : c^2+s^2=1 := Real.cos_sq_add_sin_sq a
  have hc1 : c^2 < 1 := by nlinarith only [hsc, sq_pos_of_pos hs]
  have hDc : D*c-E=Real.cos b := by
    dsimp [D,E,s,c]
    rw [Real.sin_sub]
    have hsa : Real.sin a ≠ 0 := hs.ne'
    field_simp [hsa]
    ring
  have hDs : D*s=Real.sin b := by
    exact div_mul_cancel₀ _ hs.ne'
  have hEc : D/c-E=Real.cos (b-a)/c := by
    have hex := Real.sin_add (b-a) a
    rw [sub_add_cancel] at hex
    change Real.sin b/s/c-Real.sin (b-a)/s=Real.cos (b-a)/c
    change Real.sin b = Real.sin (b-a)*c+Real.cos (b-a)*s at hex
    rw [hex]
    field_simp
    ring
  have hm : D*c-E ≤ 0 := by
    rw [hDc]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> linarith
  have hp : 0 ≤ D/c-E := by
    rw [hEc]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith,hba⟩) hc.le
  let F := axes R G hR hG hRG
  obtain ⟨L,M,δ,hLM,hq,hd,hz⟩ := RingPlacementIVT.scalar_zero k c D E
    (dotProduct B F.e) (dotProduct B F.r) (dotProduct B F.g)
    ((sq_lt_one_iff_abs_lt_one _).2 hRG).le hc hc1 hm hp
  obtain ⟨X,Y,hX,hY,hXY,hr,hg,hB⟩ := build_contacts F hLM hq hd hz
  obtain ⟨W,hW,hXW,hG',hB'⟩ := contacts_to_frame hs hsc hDc hDs hX hY hXY hg hB
  exact ⟨X,W,hX,hW,hXW,hr,hG',hB'⟩

theorem placement_of_gaps (R G B : V)
    (hR : dotProduct R R=1) (hG : dotProduct G G=1) (hB : dotProduct B B=1)
    (hRG : |dotProduct R G| < 1) (hGB : |dotProduct G B| < 1)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < Real.pi)
    (ha' : a ≤ Real.pi/2) (hba : b-a ≤ Real.pi/2) (hpb : Real.pi-b ≤ Real.pi/2) :
    placement R G B a b := by
  rcases ha'.lt_or_eq with hlt | rfl
  · exact acute R G B hR hG hRG a b ha hlt hab hb hba hpb
  · have piPos := Real.pi_pos
    obtain ⟨u,w,hu,hw,huw,hGu,hB',hR'⟩ := acute G B R hG hB hGB
      (b-Real.pi/2) (Real.pi/2) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have hwR : dotProduct R w = 0 := by simpa using hR'
    have hwu : dotProduct w u = 0 := (dotProduct_comm _ _).trans huw
    refine ⟨-w,u,by simp [neg_dotProduct,dotProduct_neg,hw],hu,by simp [neg_dotProduct,hwu],
      by simp [dotProduct_neg,hwR],by simpa using hGu,?_⟩
    simpa [Real.cos_sub_pi_div_two,Real.sin_sub_pi_div_two,add_comm] using hB'

end SphericalRing

theorem OMA.solution : type_of% @OMA.S_mo_433804.main := by
  intro R G B hR hG hB hRG hGB _ a b ha hab hb ha' hba hpb
  exact SphericalRing.placement_of_gaps R G B hR hG hB hRG hGB a b ha hab hb ha' hba hpb
