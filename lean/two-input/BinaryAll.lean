import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

noncomputable section
namespace Binary
open Set Filter Topology

def g (a x : ℝ) := x^a - x^(1-a) - 2^(a-1)*(x-1)
def gp (a x : ℝ) := a*x^(a-1) - (1-a)*x^(-a) - 2^(a-1)
def k (a : ℝ) := 2*a-1-2^(a-1)
theorem g1 (a : ℝ) : g a 1 = 0 := by simp [g]
theorem gp1 (a : ℝ) : gp a 1 = k a := by simp [gp,k]; ring

theorem dg (a x : ℝ) (h : 0 < x) : HasDerivAt (g a) (gp a x) x := by
  have d := hasDerivAt_id' x
  have u := (d.rpow_const (p:=a) (Or.inl h.ne')).sub
    (d.rpow_const (p:=1-a) (Or.inl h.ne'))
  convert u.sub ((d.sub_const 1).const_mul ((2:ℝ)^(a-1))) using 1 <;> try rfl
  unfold gp
  rw [show 1-a-1= -a by ring]
  ring

theorem dgp (a x : ℝ) (h : 0 < x) :
    HasDerivAt (gp a) (a*(a-1)*(x^(a-2)-x^(-a-1))) x := by
  have d := hasDerivAt_id' x
  have u := ((d.rpow_const (p:=a-1) (Or.inl h.ne')).const_mul a).sub
    ((d.rpow_const (p:= -a) (Or.inl h.ne')).const_mul (1-a))
  convert u.sub_const ((2:ℝ)^(a-1)) using 1 <;> try rfl
  rw [show a-1-1=a-2 by ring]
  ring

theorem mvtG (a x y : ℝ) (hx : 1 ≤ x) (hy : x < y) :
    ∃ z ∈ Ioo x y, gp a z * (y-x) = g a y - g a x := by
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (g a) (gp a) hy
    (fun r hr => (dg a r (by linarith [hr.1])).continuousAt.continuousWithinAt)
    (fun r hr => dg a r (by linarith [hr.1]))
  exact ⟨z,hz,(eq_div_iff (sub_pos.mpr hy).ne').mp e⟩

theorem gpMono (a : ℝ) (ha : 1 < a) : StrictMonoOn (gp a) (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x hx => (dgp a x (by linarith [mem_Ici.mp hx])).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  rw [(dgp a x (by linarith)).deriv]
  exact mul_pos (mul_pos (by linarith) (by linarith))
    (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)))

theorem gFair (a x : ℝ) (ha : 0 < a) (hne : a ≠ 1) (hx : 1 < x)
    (h : a < 1 ∨ 0 ≤ k a) : 0 < (a-1)*g a x := by
  rcases lt_or_gt_of_ne hne with l|l
  · apply mul_pos_of_neg_of_neg (by linarith)
    by_cases b : a ≤ 1-a
    · unfold g
      exact sub_neg.mpr (lt_of_le_of_lt
        (sub_nonpos.mpr (Real.rpow_le_rpow_of_exponent_le hx.le b))
        (mul_pos (by positivity) (by linarith)))
    have u : k a < 0 := by
      have e := Real.add_one_le_exp (Real.log 2*(a-1))
      rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at e
      have j := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      unfold k
      nlinarith
    obtain ⟨z,hz,e⟩ := mvtG a 1 x le_rfl hx
    rw [g1] at e
    have m : StrictAntiOn (gp a) (Ici 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici _)
      · exact fun r hr => (dgp a r (by linarith [mem_Ici.mp hr])).continuousAt.continuousWithinAt
      intro r hr
      rw [interior_Ici,mem_Ioi] at hr
      rw [(dgp a r (by linarith)).deriv]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (by linarith))
        (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt hr (by linarith)))
    have j := m ((mem_Ici.mpr le_rfl)) (mem_Ici.mpr hz.1.le) hz.1
    rw [gp1] at j
    linarith [mul_neg_of_neg_of_pos (lt_trans j u) (sub_pos.mpr hx)]
  · have hk := h.resolve_left (by linarith)
    obtain ⟨z,hz,e⟩ := mvtG a 1 x le_rfl hx
    rw [g1] at e
    have j := gpMono a l (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz.1.le) hz.1
    rw [gp1] at j
    exact mul_pos (by linarith) (by linarith [mul_pos (lt_of_le_of_lt hk j) (sub_pos.mpr hx)])

theorem otherRoot (a : ℝ) (ha : 1 < a) (hk : k a < 0) :
    ∃ r ∈ Ioo (1:ℝ) 2, g a r = 0 := by
  have d := (dg a 1 (by norm_num)).tendsto_slope_zero_right
  rw [gp1] at d
  have ev := d.eventually (gt_mem_nhds hk)
  have et : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have eu : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨t,ht,ht',ht''⟩ := (ev.and (et.and eu)).exists
  change t⁻¹ • (g a (1+t)-g a 1) < 0 at ht
  change 0 < t at ht'
  change t < 1 at ht''
  rw [g1,sub_zero,smul_eq_mul] at ht
  have hl : g a (1+t)<0 := neg_of_mul_neg_right ht (by positivity)
  have hr : 0 < g a 2 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (show 1-a < a-1 by linarith)
    unfold g
    rw [Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)] at h ⊢
    linarith
  obtain ⟨r,hr',e⟩ := intermediate_value_Icc (show 1+t ≤ 2 by linarith)
    (f:=g a) (fun z hz => (dg a z (by linarith [hz.1])).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc _ _ from ⟨hl.le,hr.le⟩)
  refine ⟨r,⟨by linarith [hr'.1], ?_⟩,e⟩
  exact lt_of_le_of_ne hr'.2 (by intro ee; rw [ee] at e; linarith)

theorem rootSigns (a r : ℝ) (ha : 1 < a) (hr : 1 < r) (e : g a r = 0) :
    (∀ x ∈ Ioo 1 r, g a x < 0) ∧ (∀ x, r < x → 0 < g a x) := by
  have cmp : ∀ x y z : ℝ, 1 ≤ x → x < y → y < z →
      (g a y-g a x)/(y-x) < (g a z-g a y)/(z-y) := by
    intro x y z h hx hy
    obtain ⟨u,hu,eu⟩ := mvtG a x y h hx
    obtain ⟨v,hv,ev⟩ := mvtG a y z (by linarith) hy
    rw [← (eq_div_iff (sub_pos.mpr hx).ne').mpr eu, ← (eq_div_iff (sub_pos.mpr hy).ne').mpr ev]
    exact gpMono a ha (mem_Ici.mpr (by linarith [hu.1])) (mem_Ici.mpr (by linarith [hv.1]))
      (lt_trans hu.2 hv.1)
  constructor
  · intro x hx
    have c := cmp 1 x r le_rfl hx.1 hx.2
    rw [g1,e] at c
    by_contra! bad
    exact c.not_ge (le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hx.2.le))
      (div_nonneg (by linarith) (sub_nonneg.mpr hx.1.le)))
  · intro x hx
    have c := cmp 1 r x le_rfl hr hx
    rw [g1,e,sub_zero,sub_zero,zero_div] at c
    rwa [lt_div_iff₀ (sub_pos.mpr hx),zero_mul] at c


theorem threshold :
    ∃ β ∈ Ioo (3:ℝ) 4, k β = 0 ∧
    (∀ a, 1 < a → a < β → 0 < k a) ∧ (∀ a, β < a → k a < 0) := by
  have c : Continuous k := by
    unfold k
    exact (continuous_const.mul continuous_id' |>.sub continuous_const).sub
      (continuous_const.rpow (continuous_id'.sub continuous_const) (fun _ => Or.inl (by norm_num)))
  have c3 : 0 < k 3 := by unfold k; norm_num [show (3:ℝ)-1=2 by norm_num, Real.rpow_two]
  have c4 : k 4 < 0 := by
    unfold k
    rw [show (4:ℝ)-1 = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  obtain ⟨b,h,e⟩ := intermediate_value_Icc' (show (3:ℝ) ≤ 4 by norm_num) c.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨c4.le,c3.le⟩)
  have hb : 1 < b := by linarith [h.1]
  have cv : StrictConvexOn ℝ Set.univ (fun x : ℝ => (2:ℝ)^(x-1)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ he u v hu hv huv
    have l := Real.log_pos (by norm_num : (1:ℝ)<2)
    have neq : Real.log 2*(x-1) ≠ Real.log 2*(y-1) := by
      intro eq
      exact he (by linarith [mul_left_cancel₀ l.ne' eq])
    have := strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) neq hu hv huv
    simp only [smul_eq_mul, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    simp only [smul_eq_mul] at this
    rw [show Real.log 2*(u*x+v*y-1)=u*(Real.log 2*(x-1))+v*(Real.log 2*(y-1)) by
      linarith [congrArg (fun t => t*Real.log 2) huv]]
    exact this
  have z : ((2:ℝ)^(b-1)-2^(1-1:ℝ))/(b-1)=2 := by
    rw [sub_self,Real.rpow_zero,div_eq_iff (sub_pos.mpr hb).ne']
    unfold k at e; linarith
  refine ⟨b, ⟨lt_of_le_of_ne h.1 ?_,lt_of_le_of_ne h.2 ?_⟩,e,?_,?_⟩
  · intro u; rw [← u] at e; linarith
  · intro u; rw [u] at e; linarith
  · intro a ha hab
    have u := cv.secant_strict_mono (Set.mem_univ 1) (Set.mem_univ a) (Set.mem_univ b)
      ha.ne' hb.ne' hab
    rw [z,sub_self,Real.rpow_zero,div_lt_iff₀ (sub_pos.mpr ha)] at u
    unfold k; linarith
  · intro a ha
    have u := cv.secant_strict_mono (Set.mem_univ 1) (Set.mem_univ b) (Set.mem_univ a)
      hb.ne' (by linarith) ha
    rw [z,sub_self,Real.rpow_zero,lt_div_iff₀ (show 0 < a-1 by linarith)] at u
    unfold k; linarith
def T (a x : ℝ) := (a-1)*((x^2)^a+(2*(x*(1-x)))^a+((1-x)^2)^a)
def derivT (a x : ℝ) := 2*a*(x*(1-x))^(a-1)*(1-x)*((a-1)*g a (x/(1-x)))

theorem split (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x*(x^2)^t = (x*y)^t*y*(x/y)^(t+1) ∧
    y*(y^2)^t = (x*y)^t*y*(x/y)^(-t) := by
  rw [Real.rpow_add_one (div_pos hx hy).ne', Real.rpow_neg (div_pos hx hy).le,
    Real.div_rpow hx.le hy.le, Real.mul_rpow hx.le hy.le, sq, sq,
    Real.mul_rpow hx.le hx.le, Real.mul_rpow hy.le hy.le]
  have a := Real.rpow_pos_of_pos hx t
  have b := Real.rpow_pos_of_pos hy t
  constructor <;> field_simp

theorem dT (a x : ℝ) (h : 0 < x) (j : x < 1) : HasDerivAt (T a) (derivT a x) x := by
  have i := hasDerivAt_id' x
  have l := i.const_sub 1
  have b := sub_pos.mpr j
  have u := (i.pow 2).rpow_const (p:=a) (Or.inl (pow_ne_zero 2 h.ne'))
  have v := ((i.mul l).const_mul 2).rpow_const (p:=a)
    (Or.inl (mul_pos (show (0:ℝ)<2 by norm_num) (mul_pos h b)).ne')
  have w := (l.pow 2).rpow_const (p:=a) (Or.inl (pow_ne_zero 2 b.ne'))
  convert ((u.add v).add w).const_mul (a-1) using 1 <;> try rfl
  simp only [Pi.pow_apply, Pi.mul_apply]
  norm_num
  unfold derivT g
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (mul_pos h b).le]
  obtain ⟨ex,ey⟩ := split x (1-x) (a-1) h b
  rw [sub_add_cancel] at ex
  rw [show -(a-1) = 1-a by ring] at ey
  have c : (1-x)*(x/(1-x)-1) = 2*x-1 := by field_simp; ring
  linarith only [congrArg (fun t => 2*a*(a-1)*t) ex, congrArg (fun t => 2*a*(a-1)*t) ey,
    congrArg (fun t => 2*a*(a-1)*(x*(1-x))^(a-1)*2^(a-1)*t) c]

theorem minOfSigns (a m : ℝ) (ha : 0 < a) (hm : 1/2 ≤ m) (hm' : m < 1)
    (left : ∀ x ∈ Ioo (1/2) m, (a-1)*g a (x/(1-x)) < 0)
    (right : ∀ x ∈ Ioo m 1, 0 < (a-1)*g a (x/(1-x))) :
    ∀ x ∈ Icc (1/2) 1, x ≠ m → T a m < T a x := by
  have cv : Continuous (T a) := by
    unfold T
    fun_prop (disch := exact Or.inr ha.le)
  have h : ∀ u v : ℝ, 0 < u → u < v → v ≤ 1 →
      ∃ z ∈ Ioo u v, derivT a z*(v-u)=T a v-T a u := by
    intro u v hu hv hv'
    obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (T a) (derivT a) hv
      cv.continuousOn (fun z hz => dT a z (hu.trans hz.1) (lt_of_lt_of_le hz.2 hv'))
    exact ⟨z,hz,(eq_div_iff (sub_pos.mpr hv).ne').mp e⟩
  intro x hx e
  rcases lt_or_gt_of_ne e with l|r
  · obtain ⟨z,hz,hv⟩ := h x m (by linarith [hx.1]) l hm'.le
    have hz0 : 0 < z := by linarith [hx.1,hz.1]
    have hz1 : 0 < 1-z := by linarith [hz.2]
    have neg : derivT a z < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (left z ⟨lt_of_le_of_lt hx.1 hz.1,hz.2⟩)
    linarith [mul_neg_of_neg_of_pos neg (sub_pos.mpr l)]
  · obtain ⟨z,hz,hv⟩ := h m x (by linarith) r hx.2
    have hz0 : 0 < z := by linarith [hz.1]
    have hz1 : 0 < 1-z := by linarith [hz.2,hx.2]
    have pos : 0 < derivT a z :=
      mul_pos (by positivity) (right z ⟨hz.1,lt_of_lt_of_le hz.2 hx.2⟩)
    linarith [mul_pos pos (sub_pos.mpr r)]

theorem diagFair (a : ℝ) (ha : 0 < a) (ne : a ≠ 1) (h : a < 1 ∨ 0 ≤ k a) :
    ∀ x ∈ Icc (1/2) 1, x ≠ 1/2 → T a (1/2) < T a x := by
  apply minOfSigns a (1/2) ha le_rfl (by norm_num)
  · intro x hx
    linarith [hx.1,hx.2]
  · intro x hx
    apply gFair _ _ ha ne _ h
    rw [lt_div_iff₀ (sub_pos.mpr hx.2)]
    linarith [hx.1]

theorem diagBias (a r : ℝ) (ha : 1 < a) (hr : 1 < r) (e : g a r=0) :
    ∀ x ∈ Icc (1/2) 1, x ≠ r/(1+r) → T a (r/(1+r)) < T a x := by
  have rp : 0 < 1+r := by linarith
  apply minOfSigns a _ (by linarith) ((le_div_iff₀ rp).mpr (by linarith))
    ((div_lt_iff₀ rp).mpr (by linarith))
  · intro x hx
    have z := (lt_div_iff₀ rp).mp hx.2
    have p : 0 < 1-x := by nlinarith [hx.1]
    apply mul_neg_of_pos_of_neg (by linarith)
    apply (rootSigns a r ha hr e).1
    exact ⟨(lt_div_iff₀ p).mpr (by linarith [hx.1]), (div_lt_iff₀ p).mpr (by linarith)⟩
  · intro x hx
    have z := (div_lt_iff₀ rp).mp hx.1
    apply mul_pos (by linarith)
    apply (rootSigns a r ha hr e).2
    exact (lt_div_iff₀ (sub_pos.mpr hx.2)).mpr (by linarith)

def φ (a z : ℝ) := (a-1)*z^a
def slope (a z : ℝ) := (a-1)*a*z^(a-1)

theorem stronger {a x y : ℝ} (ha : 0 < a) (ne : a ≠ 1) (hx : 0 < x) (h : x < y) :
    slope a x < slope a y := by
  unfold slope
  rcases lt_or_gt_of_ne ne with e|e
  · exact mul_lt_mul_of_neg_left (Real.rpow_lt_rpow_of_neg hx h (by linarith))
      (mul_neg_of_neg_of_pos (by linarith) ha)
  · exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le h (by linarith))
      (mul_pos (by linarith) ha)

theorem strictTangent (a z y : ℝ) (ha : 0 < a) (ne : a ≠ 1) (hz : 0 < z) (hy : 0 ≤ y) :
    φ a z + slope a z*(y-z) ≤ φ a y ∧
    (φ a z + slope a z*(y-z) = φ a y → y=z) := by
  have cv : Continuous (φ a) :=
    continuous_const.mul (continuous_id'.rpow_const (fun _ => Or.inr ha.le))
  have m : ∀ u v : ℝ, 0 ≤ u → u < v →
      ∃ r ∈ Set.Ioo u v, slope a r*(v-u) = φ a v - φ a u := by
    intro u v hu hv
    have der : ∀ x ∈ Set.Ioo u v, HasDerivAt (φ a) (slope a x) x := by
      intro x hx
      have d := ((hasDerivAt_id' x).rpow_const (p:=a)
        (Or.inl (lt_of_le_of_lt hu hx.1).ne')).const_mul (a-1)
      convert d using 1 <;> try rfl
      unfold slope
      ring
    obtain ⟨r,hr,e⟩ := exists_hasDerivAt_eq_slope _ _ hv cv.continuousOn der
    exact ⟨r,hr,(eq_div_iff (sub_pos.mpr hv).ne').mp e⟩

  rcases lt_trichotomy y z with h|h|h
  · obtain ⟨r,hr,e⟩ := m y z hy h
    have s := mul_lt_mul_of_pos_right (stronger ha ne (lt_of_le_of_lt hy hr.1) hr.2)
      (sub_pos.mpr h)
    constructor
    · linarith
    · intro eq; linarith
  · rw [h]; simp
  · obtain ⟨r,hr,e⟩ := m z y hz.le h
    have s := mul_lt_mul_of_pos_right (stronger ha ne hz hr.1) (sub_pos.mpr h)
    constructor
    · linarith
    · intro eq; linarith

def B (a p q : ℝ) := φ a (p*q)+φ a (p*(1-q)+q*(1-p))+φ a ((1-p)*(1-q))
theorem same (a p : ℝ) : B a p p=T a p := by
  unfold B T φ
  rw [sq,sq,show p*(1-p)+p*(1-p)=2*(p*(1-p)) by ring]
  ring

theorem mirror (a p q : ℝ) : B a (1-p) (1-q)=B a p q := by
  unfold B
  rw [sub_sub_cancel,sub_sub_cancel,show (1-p)*q+(1-q)*p=p*(1-q)+q*(1-p) by ring]
  ring

theorem reducePair (a p q : ℝ) (ha : 0 < a) (ne : a ≠ 1)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (orient : 1 ≤ p+q) :
    ∃ m ∈ Icc (1/2:ℝ) 1, T a m ≤ B a p q ∧ (T a m = B a p q → p=m ∧ q=m) := by
  let x := p*q
  let y := p*(1-q)+q*(1-p)
  let z := (1-p)*(1-q)
  have px : 0 ≤ x := mul_nonneg hp.1 hq.1
  have py : 0 ≤ y := add_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hq.2))
    (mul_nonneg hq.1 (sub_nonneg.mpr hp.2))
  have pz : 0 ≤ z := mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)
  have total : x+y+z=1 := by unfold x y z; ring
  have ord : z ≤ x := by unfold z x; linarith
  have disc : y^2 - 4*x*z = (p-q)^2 := by unfold x y z; ring
  change ∃ m ∈ Icc _ _, T a m ≤ φ a x + φ a y + φ a z ∧
    (T a m = φ a x + φ a y + φ a z → p=m ∧ q=m)
  by_cases hi : 1/2 < y
  · have A := (strictTangent a (1/4) x ha ne (by norm_num) px).1
    have C := (strictTangent a (1/4) z ha ne (by norm_num) pz).1
    have D := (strictTangent a (1/2) y ha ne (by norm_num) py).1
    have u := mul_pos (sub_pos.mpr (stronger ha ne (show (0:ℝ)<1/4 by norm_num)
      (show (1:ℝ)/4<1/2 by norm_num))) (sub_pos.mpr hi)
    have e : T a (1/2) = φ a (1/4)+φ a (1/2)+φ a (1/4) := by
      rw [← same]; unfold B; norm_num
    have h : T a (1/2) < φ a x + φ a y + φ a z := by
      linarith only [e,A,C,D,u,congrArg (fun t => slope a (1/4)*t) total]
    exact ⟨1/2,⟨le_rfl,by norm_num⟩,h.le,fun eq => False.elim (h.ne eq)⟩
  have hmem : y ∈ Icc (2*(1*(1-1))) (2*((1/2)*(1-1/2))) := by constructor <;> linarith
  obtain ⟨m,hm,em⟩ := intermediate_value_Icc' (show (1:ℝ)/2 ≤ 1 by norm_num)
    (f:=fun r => 2*(r*(1-r))) (by fun_prop) hmem
  change 2*(m*(1-m))=y at em
  have sum : x+z=m^2+(1-m)^2 := by linarith
  have cmp : m^2 ≤ x := by
    by_contra! bad
    have c : x*z > m^2*(1-m)^2 := by
      nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < m^2-z by linarith),
        congrArg (fun t => m^2*t) sum]
    nlinarith [congrArg (fun t => t^2) em, sq_nonneg (p-q)]
  have e : T a m = φ a (m^2)+φ a y+φ a ((1-m)^2) := by
    unfold T φ; rw [em]; ring
  have sameInputs : x=m^2 → p=m ∧ q=m := by
    intro ex
    have ez : z=(1-m)^2 := by linarith
    rw [ex,ez,← em] at disc
    have pq : p=q := by nlinarith [sq_nonneg (p-q)]
    unfold x at ex
    rw [pq] at ex
    have hqm : q=m := by nlinarith [hq.1, hm.1]
    exact ⟨pq.trans hqm,hqm⟩
  refine ⟨m,hm,?_⟩
  by_cases one : m=1
  · have ex : x=m^2 := by rw [one] at cmp sum ⊢; linarith
    have ez : z=(1-m)^2 := by linarith
    exact ⟨by rw [e,ex,ez],fun _ => sameInputs ex⟩
  have rm : 0 < 1-m := sub_pos.mpr (lt_of_le_of_ne hm.2 one)
  have pm : 0 < m := by linarith [hm.1]
  have A := strictTangent a (m^2) x ha ne (by positivity) px
  have C := strictTangent a ((1-m)^2) z ha ne (by positivity) pz
  have sl : slope a ((1-m)^2) ≤ slope a (m^2) := by
    rcases lt_or_eq_of_le (show (1-m)^2 ≤ m^2 by nlinarith [hm.1]) with h|h
    · exact (stronger ha ne (by positivity) h).le
    · rw [h]
  have d := mul_nonneg (sub_nonneg.mpr sl) (sub_nonneg.mpr cmp)
  have u := congrArg (fun v => slope a ((1-m)^2)*v) sum
  constructor
  · linarith only [A.1,C.1,d,e,u]
  · intro b
    exact sameInputs (A.2 (by linarith only [A.1,C.1,d,e,u,b]))

def power (a p q : ℝ) := (p*q)^a+(p*(1-q)+q*(1-p))^a+((1-p)*(1-q))^a
def entropy (a p q : ℝ) := Real.log (power a p q) / (1-a)

theorem positive (a p q : ℝ) (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    0 < power a p q := by
  have px := mul_nonneg hp.1 hq.1
  have py := add_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hq.2))
    (mul_nonneg hq.1 (sub_nonneg.mpr hp.2))
  have pz := mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)
  have h : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z=1 → 0 < x^a+y^a+z^a := by
    intro x y z a1 a2 a3 e
    rcases a1.eq_or_lt with h|h
    · rcases a2.eq_or_lt with l|l
      · exact add_pos_of_nonneg_of_pos (add_nonneg (Real.rpow_nonneg a1 _) (Real.rpow_nonneg a2 _))
          (Real.rpow_pos_of_pos (by linarith) _)
      · exact add_pos_of_pos_of_nonneg
          (add_pos_of_nonneg_of_pos (Real.rpow_nonneg a1 _) (Real.rpow_pos_of_pos l _))
          (Real.rpow_nonneg a3 _)
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos h _) (Real.rpow_nonneg a2 _))
        (Real.rpow_nonneg a3 _)
  exact h _ _ _ px py pz (by ring)

def Opt (a m : ℝ) : Prop :=
  ∀ p q : ℝ, p ∈ Icc (0:ℝ) 1 → q ∈ Icc (0:ℝ) 1 →
    entropy a p q ≤ entropy a m m ∧
    (entropy a p q = entropy a m m ↔ (p=m ∧ q=m) ∨ (p=1-m ∧ q=1-m))

theorem global (a m : ℝ) (ha : 0 < a) (ne : a ≠ 1) (hm : m ∈ Icc (1/2:ℝ) 1)
    (opt : ∀ x ∈ Icc (1/2:ℝ) 1, x ≠ m → T a m < T a x) : Opt a m := by
  have ori : ∀ p q : ℝ, p ∈ Icc (0:ℝ) 1 → q ∈ Icc (0:ℝ) 1 → 1 ≤ p+q →
      B a m m ≤ B a p q ∧ (B a m m = B a p q → p=m ∧ q=m) := by
    intro p q hp hq h
    obtain ⟨w,hw,b,e⟩ := reducePair a p q ha ne hp hq h
    rw [same]
    by_cases eq : w=m
    · subst w; exact ⟨b,e⟩
    have lt := lt_of_lt_of_le (opt w hw eq) b
    exact ⟨lt.le, fun he => False.elim (lt.ne he)⟩
  intro p q hp hq
  have h : B a m m ≤ B a p q ∧
      (B a m m = B a p q → (p=m ∧ q=m) ∨ (p=1-m ∧ q=1-m)) := by
    by_cases h : 1 ≤ p+q
    · have u := ori p q hp hq h
      exact ⟨u.1, fun e => Or.inl (u.2 e)⟩
    have u := ori (1-p) (1-q) (by constructor <;> linarith [hp.1,hp.2])
      (by constructor <;> linarith [hq.1,hq.2]) (by linarith)
    rw [mirror] at u
    refine ⟨u.1,fun e => Or.inr ?_⟩
    constructor <;> linarith [(u.2 e).1,(u.2 e).2]
  have fac : ∀ u v : ℝ, B a u v = (a-1)*power a u v := by
    intro u v; unfold B φ power; ring
  by_cases e : B a m m = B a p q
  · have d := h.2 e
    rw [fac,fac] at e
    have sameP := mul_left_cancel₀ (sub_ne_zero.mpr ne) e
    have eq : entropy a p q = entropy a m m := by unfold entropy; rw [sameP]
    exact ⟨eq.le,iff_of_true eq d⟩
  have b := lt_of_le_of_ne h.1 e
  rw [fac,fac] at b
  have lt : entropy a p q < entropy a m m := by
    unfold entropy
    rcases lt_or_gt_of_ne ne with h1|h1
    · have t : power a p q < power a m m := by
        by_contra! bad
        exact b.not_ge (mul_le_mul_of_nonpos_left bad (by linarith))
      exact div_lt_div_of_pos_right (Real.log_lt_log (positive a p q hp hq) t) (by linarith)
    · have t := lt_of_mul_lt_mul_left b (by linarith)
      have mp : m ∈ Icc (0:ℝ) 1 := ⟨by linarith [hm.1],hm.2⟩
      exact div_lt_div_of_neg_of_lt (by linarith) (Real.log_lt_log (positive a m m mp mp) t)
  refine ⟨lt.le,⟨fun h0 => False.elim (lt.ne h0),?_⟩⟩
  rintro (⟨rfl,rfl⟩ | ⟨h1,h2⟩)
  · rfl
  · rw [h1,h2] at e
    exact False.elim (e (mirror a m m).symm)

/-- All finite positive orders except Shannon (handled separately). -/
theorem binaryClassification :
    ∃ β ∈ Ioo (3:ℝ) 4, k β = 0 ∧
      (∀ b, 1 < b → k b = 0 → b = β) ∧
      (∀ a, 0 < a → a ≤ β → a ≠ 1 → Opt a (1/2)) ∧
      (∀ a, β < a → ∃ r ∈ Ioo (1:ℝ) 2, g a r = 0 ∧
        (∀ s, 1 < s → g a s = 0 → s = r) ∧
        r/(1+r) ∈ Ioo (1/2:ℝ) (2/3) ∧ Opt a (r/(1+r))) := by
  obtain ⟨b,hb,eb,l,u⟩ := threshold
  refine ⟨b,hb,eb,?_,?_,?_⟩
  · intro v hv e
    rcases lt_trichotomy v b with c|c|c
    · linarith [l v hv c]
    · exact c
    · linarith [u v c]
  · intro a ha ab ne
    apply global a _ ha ne ⟨le_rfl,by norm_num⟩
    apply diagFair a ha ne
    rcases lt_or_gt_of_ne ne with c|c
    · exact Or.inl c
    right
    rcases ab.eq_or_lt with e|e
    · rw [e,eb]
    · exact (l a c e).le
  · intro a ha
    have ap : 1 < a := by linarith [hb.1]
    obtain ⟨r,hr,e⟩ := otherRoot a ap (u a ha)
    have pos : 0 < 1+r := by linarith [hr.1]
    have m : r/(1+r) ∈ Ioo (1/2:ℝ) (2/3) :=
      ⟨(lt_div_iff₀ pos).mpr (by linarith [hr.1]),(div_lt_iff₀ pos).mpr (by linarith [hr.2])⟩
    refine ⟨r,hr,e,?_,m,global a _ (by linarith) ap.ne'
      ⟨m.1.le, by linarith [m.2]⟩ (diagBias a r ap hr.1 e)⟩
    intro s hs es
    have d := rootSigns a r ap hr.1 e
    rcases lt_trichotomy s r with c|c|c
    · linarith [d.1 s ⟨hs,c⟩]
    · exact c
    · linarith [d.2 s c]


theorem oddsForm (r a : ℝ) (h : 1 < r) :
    g a r = r*r^(a-1) - (r⁻¹)^(a-1) - (r-1)*2^(a-1) := by
  have hp : 0 < r := by linarith
  unfold g
  rw [Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, show -(a-1) = 1-a by ring,
      Real.rpow_sub_one hp.ne' a]
  field_simp

theorem pushRoot (r a b : ℝ) (hr : 1 < r) (ha : 1 < a) (hab : a < b)
    (e : g a r = 0) : g b r < 0 := by
  let t := (b-1)/(a-1)
  have ht : 1 < t := (lt_div_iff₀ (sub_pos.mpr ha)).mpr (by linarith)
  have hpos : 0 < r := by linarith
  let X := (r⁻¹)^(a-1)
  let Y := (2:ℝ)^(a-1)
  have x : 0 < X := by unfold X; positivity
  have y : 0 < Y := by unfold Y; positivity
  have lt : X < Y := Real.rpow_lt_rpow (by positivity)
    (show r⁻¹<2 by rw [← one_div,div_lt_iff₀ hpos]; linarith) (by linarith)
  have cv := (strictConvexOn_rpow ht).2 (Set.mem_Ici.mpr x.le) (Set.mem_Ici.mpr y.le)
    lt.ne (show 0 < 1/r by positivity) (show 0 < (r-1)/r by exact div_pos (by linarith) hpos)
    (by field_simp; ring)
  rw [oddsForm r a hr] at e
  have av : 1/r*X+(r-1)/r*Y = r^(a-1) := by
    unfold X Y
    field_simp
    rw [one_div]
    linarith
  simp only [smul_eq_mul, av] at cv
  have powId : ∀ z : ℝ, 0 < z → (z^(a-1))^t = z^(b-1) := by
    intro z hz
    rw [← Real.rpow_mul hz.le, show (a-1)*t = b-1 from mul_div_cancel₀ _ (sub_pos.mpr ha).ne']
  unfold X Y at cv
  rw [powId _ hpos, powId _ (by positivity), powId _ (by norm_num)] at cv
  rw [oddsForm r b hr]
  field_simp at cv
  rw [one_div] at cv
  linarith

theorem biasStrict (r s a b : ℝ) (hr : 1 < r) (hs : 1 < s)
    (ha : 1 < a) (hab : a < b) (e : g a r = 0) (f : g b s = 0) :
    r/(1+r) < s/(1+s) := by
  have h := pushRoot r a b hr ha hab e
  have ls : r < s := by
    by_contra! bad
    rcases bad.eq_or_lt with z|z
    · rw [z] at f; linarith
    · linarith [(rootSigns b s (by linarith) hs f).2 r z]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

#print axioms biasStrict

#print axioms binaryClassification
end Binary
end
