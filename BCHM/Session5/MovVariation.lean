module

public import BCHM.Intersection
public import BCHM.Session1.BBAffine
public import BCHM.Session1.BBSections
import BCHM.Session1.ChartClearing
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Polynomial

/-! Prime-by-prime control of changes in dimensions of spaces of sections.
The basic affine chart around each prime allows one to avoid that prime
over an arbitrary field while imposing all other pole bounds. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module
open scoped Classical
universe u
namespace BCHM.NV.Growth
open BB Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X}

def Matches (H : Divisor X) (S : Finset (Prime X)) (P : Prime X) (n m : ℕ) (a : ℝ) : Prop :=
  ∃ t : X.F, t ≠ 0 ∧ (ord P t : ℝ) + n*H P = a ∧
    ∀ Q, Q ≠ P → (if Q ∈ S then (m : ℝ) else 0) ≤ (ord Q t : ℝ) + n*H Q

variable {S : Finset (Prime X)} {P : Prime X}

theorem Matches.add {n n' m m' : ℕ} {a a' : ℝ}
    (h : Matches H S P n m a) (h' : Matches H S P n' m' a') :
    Matches H S P (n+n') (m+m') (a+a') := by
  obtain ⟨s,hs,he,hg⟩ := h
  obtain ⟨t,ht,he',hg'⟩ := h'
  refine ⟨s*t,mul_ne_zero hs ht,?_,fun Q hQ => ?_⟩
  · unfold ord at *
    rw [Scheme.ord_mul hs ht,Int.cast_add,Nat.cast_add]
    linarith
  specialize hg Q hQ
  specialize hg' Q hQ
  unfold ord at *
  rw [Scheme.ord_mul hs ht,Int.cast_add,Nat.cast_add,Nat.cast_add]
  split_ifs at * <;> linarith

theorem Matches.scale {n m : ℕ} {a : ℝ} (h : Matches H S P n m a) (r : ℕ) :
    Matches H S P (n*r) (m*r) (r*a) := by
  obtain ⟨s,hs,he,hg⟩ := h
  refine ⟨s^r,pow_ne_zero _ hs,?_,fun Q hQ => ?_⟩
  · unfold ord at *
    rw [Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← he]
    ring
  specialize hg Q hQ
  unfold ord at *
  rw [Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Nat.cast_mul]
  split_ifs at * <;> linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg r)]

theorem calibrate (hx : IsNormal X.S) (ha : AffineSystem H)
    (S : Finset (Prime X)) (P : Prime X) (a : ℤ) :
    ∀ᶠ n : ℕ in atTop, Matches H S P n 1 a := by
  let D : Divisor X := -(∑ Q ∈ S.erase P, Q.divisor) - (a : ℝ) • P.divisor
  have hd : D P = -(a : ℝ) := by
    simp only [D,Finsupp.sub_apply,Finsupp.neg_apply,Finsupp.finsetSum_apply,
      Prime.divisor,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]
    rw [Finset.sum_eq_zero (fun Q hQ => Finsupp.single_eq_of_ne
      (Finset.mem_erase.mp hQ).1.symm),neg_zero,zero_sub]
  have hd' (Q : Prime X) (hQ : Q ≠ P) : D Q = -(if Q ∈ S then (1 : ℝ) else 0) := by
    simp [D,Prime.divisor,Finsupp.single_apply,hQ]
  have := primeStalkDVR hx P
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let f := algebraMap (X.S.presheaf.stalk P.val) X.S.functionField u ^ (-a)
  have hf : f ≠ 0 := zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hu.ne_zero)
  obtain ⟨U,hU,hf',he⟩ := eqn_at_prime (D := D) (P := P) hf
    (by rw [hd,ord,Scheme.ord_zpow_algebraMap_irreducible hu,Int.cast_neg])
  obtain ⟨s,V,hV,hs,hs',hv,hgen⟩ := ha.2 P.val
  obtain ⟨q,hq,hP⟩ := hv.exists_basicOpen_le (V := U) ⟨P.val,hU⟩ hV
  obtain ⟨g,hg,hzero,hpos⟩ := basic_boundary hx q P.val hP
  obtain ⟨l,hl⟩ := clear_poles (V := X.S.basicOpen q) (W := V) D 0 f⁻¹ g
    (inv_ne_zero hf') hg (fun Q h => by simp [he Q (hq h),ord])
    (fun Q h => by simp [hzero Q h]) (fun Q h h' => by
      rw [Finsupp.zero_apply,add_zero]
      exact_mod_cast hpos Q h h')
  let z := f⁻¹ * g^l
  have hz : z ≠ 0 := mul_ne_zero (inv_ne_zero hf') (pow_ne_zero _ hg)
  have hz' : (ord P z : ℝ) = a := by
    have h := he P (hq hP)
    unfold z ord at *
    rw [Scheme.ord_mul (inv_ne_zero hf') (pow_ne_zero _ hg),Scheme.ord_pow,
      hzero P hP,Scheme.ord_inv,mul_zero,add_zero,Int.cast_neg,← h,hd,neg_neg]
  have hv' (Q : Prime X) (h : Q.val ∈ V) : (ord Q s : ℝ) + H Q = 0 := by
    obtain ⟨-,W,hW,h'⟩ := (hgen _).mp h
    simpa using h' Q hW
  have hgood (Q : Prime X) : 0 ≤ (ord Q s : ℝ) + H Q := by
    simpa using (unroundedSectionTest H _ 1 _ hs).mp hs' Q trivial
  obtain ⟨n,hn⟩ := clear_poles (V := V) (W := ⊤) D H z s hz hs
    (by simpa only [smul_zero,add_zero] using hl) hv'
    (fun Q h hnQ => by
      simpa using generator_boundary hs hs' Q h (fun hg => hnQ ((hgen _).mpr hg)))
  filter_upwards [eventually_ge_atTop n] with m hm
  have e (Q : Prime X) (m : ℕ) : (ord Q (z*s^m) : ℝ) + m*H Q =
      (ord Q z : ℝ) + m*((ord Q s : ℝ) + H Q) := by
    unfold ord
    rw [Scheme.ord_mul hz (pow_ne_zero _ hs),Scheme.ord_pow]
    push_cast
    ring
  refine ⟨z*s^m,mul_ne_zero hz (pow_ne_zero _ hs),by rw [e,hv' P hV,hz',mul_zero,add_zero],
    fun Q hQ => ?_⟩
  specialize hn Q trivial
  rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hd' Q hQ,
    ← add_assoc,add_right_comm,e] at hn
  rw [e,Nat.cast_one]
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (hgood Q)]

theorem allMatches (hx : IsNormal X.S) (ha : AffineSystem H)
    (S : Finset (Prime X)) :
    ∃ N : ℕ, 0 < N ∧ ∀ P ∈ S, ∀ m : ℕ, ∀ a : ℤ, a.natAbs ≤ m →
      Matches H S P (N*m) m a := by
  obtain ⟨N,hN,h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (S.finite_toSet.eventually_all.mpr fun P _ =>
      (calibrate hx ha S P 0).and ((calibrate hx ha S P 1).and
        (calibrate hx ha S P (-1))))).exists
  refine ⟨N,hN,fun P hp m a hm => ?_⟩
  obtain ⟨h0,h1,h2⟩ := h P hp
  have hh : Matches H S P (N*a.natAbs) a.natAbs a := by
    cases a with
    | ofNat a => simpa using h1.scale a
    | negSucc a => simpa using h2.scale (a+1)
  simpa only [← Nat.mul_add,one_mul,Nat.add_sub_of_le hm,Int.cast_zero,mul_zero,add_zero]
    using hh.add (h0.scale (m-a.natAbs))

end BCHM.NV.Growth
end

/-! Comparison of two divisors whose coefficients differ by at most u,
via the variation in a fixed ample direction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module
open scoped Classical
universe u
namespace BCHM.NV.Growth
open BB Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {H E D : Divisor X}
variable {S : Finset (Prime X)} {P : Prime X} {N m u : ℕ}

theorem dim_eq (hx : IsNormal X.S) (D : Divisor X) :
    hZero D = finrank k (sectionSpace hx D) := by
  unfold hZero
  rw [show {t : X.F | IsSection D ⊤ 1 t} = (sectionSpace hx D : Set X.F) from rfl,
    Submodule.span_eq]

theorem sectionTest (hx : IsNormal X.S) {D : Divisor X} {x : X.F} (h : x ≠ 0) :
    x ∈ sectionSpace hx D ↔ ∀ P, 0 ≤ (ord P x : ℝ) + D P := by
  change IsSection D ⊤ 1 x ↔ _
  simpa using unroundedSectionTest D ⊤ 1 x h

def FiniteSections (hx : IsNormal X.S) : Prop :=
  ∀ D : Divisor X, Module.Finite k (sectionSpace hx D)

def Calibrated (H : Divisor X) (S : Finset (Prime X)) (N : ℕ) : Prop :=
  ∀ P ∈ S, ∀ m : ℕ, ∀ a : ℤ, a.natAbs ≤ m → Matches H S P (N*m) m a

def BoundedBy (E : Divisor X) (S : Finset (Prime X)) (m : ℕ) : Prop :=
  ∀ P, if P ∈ S then ⌊E P⌋.natAbs ≤ m else E P = 0

theorem BoundedBy.out (hb : BoundedBy E S m) {P : Prime X} (h : P ∉ S) : E P = 0 := by
  simpa [h] using hb P

theorem BoundedBy.bound (hb : BoundedBy E S m) {P : Prime X} (h : P ∈ S) :
    ⌊E P⌋.natAbs ≤ m := by simpa [h] using hb P

theorem increment (hx : IsNormal X.S) (hf : FiniteSections hx) (hm : Calibrated H S N)
    (hP : P ∈ S) (he : BoundedBy E S m) (hp : E P ≤ D P + u)
    (hl : ∀ Q, Q ≠ P → E Q ≤ D Q) :
    hZero E + hZero ((N*m) • H) ≤ hZero D + hZero ((N*(m+u)) • H) := by
  obtain ⟨s,hs,hs',hsb⟩ := hm P hP (m+u) ⌊E P⌋
    ((he.bound hP).trans (Nat.le_add_right m u))
  obtain ⟨t,ht,ht',htb⟩ := hm P hP u u (by simp)
  let A := sectionSpace hx E
  let B := sectionSpace hx ((N*m) • H)
  let C := sectionSpace hx D
  let F := sectionSpace hx ((N*(m+u)) • H)
  let f := Units.mulLeftLinearEquiv k X.F (Units.mk0 s hs)
  let g := Units.mulLeftLinearEquiv k X.F (Units.mk0 t ht)
  have : Module.Finite k A := hf _
  have : Module.Finite k B := hf _
  have : Module.Finite k C := hf _
  have : Module.Finite k F := hf _
  have h₁ : A.map f.toLinearMap ⊔ B.map g.toLinearMap ≤ F := by
    apply sup_le
    · rintro _ ⟨x,ha,rfl⟩
      change s*x ∈ F
      by_cases h : x = 0
      · exact Or.inl (by simp [h])
      apply (sectionTest hx (mul_ne_zero hs h)).mpr
      intro Q
      have hh := (show IsSection E ⊤ 1 x from ha).resolve_left h Q trivial
      simp only [Nat.cast_one,one_mul] at hh
      have he' : (⌊E Q⌋ : ℝ) ≤ (ord Q s : ℝ) + (N*(m+u) : ℕ)*H Q := by
        by_cases hq : Q = P
        · subst Q
          exact hs'.ge
        refine le_trans ?_ (hsb Q hq)
        split_ifs with hQ
        · have hq := he.bound hQ
          exact_mod_cast (show ⌊E Q⌋ ≤ ((m+u : ℕ) : ℤ) by omega)
        rw [he.out hQ,Int.floor_zero,Int.cast_zero]
      rw [ord,Scheme.ord_mul hs h,Int.cast_add,Finsupp.smul_apply,nsmul_eq_mul]
      unfold ord at hh he'
      linarith [(show (0 : ℝ) ≤ (Scheme.ord x Q.val : ℝ) + ⌊E Q⌋ by exact_mod_cast hh)]
    rintro _ ⟨x,hb,rfl⟩
    change t*x ∈ F
    by_cases h : x = 0
    · exact Or.inl (by simp [h])
    apply (sectionTest hx (mul_ne_zero ht h)).mpr
    intro Q
    have hu : 0 ≤ (ord Q t : ℝ) + (N*u : ℕ)*H Q := by
      by_cases hq : Q = P
      · subst Q
        rw [ht']
        positivity
      exact le_trans (by split <;> positivity) (htb Q hq)
    have hh := (sectionTest hx (D := (N*m) • H) h).mp hb Q
    rw [ord,Scheme.ord_mul ht h,Int.cast_add,Finsupp.smul_apply,nsmul_eq_mul,Nat.mul_add,
      Nat.cast_add]
    rw [Finsupp.smul_apply,nsmul_eq_mul] at hh
    unfold ord at hh hu
    linarith
  have h₂ : A.map f.toLinearMap ⊓ B.map g.toLinearMap ≤ C.map f.toLinearMap := by
    rintro _ ⟨⟨x,ha,rfl⟩,y,hb,e⟩
    change t*y = s*x at e
    refine ⟨x,?_,rfl⟩
    by_cases h : x = 0
    · exact Or.inl h
    apply (sectionTest hx h).mpr
    intro Q
    by_cases hq : Q = P
    · subst Q
      have hy : y ≠ 0 := fun hh => (mul_ne_zero hs h) (by rw [← e,hh,mul_zero])
      have hor := congrArg (fun z => Scheme.ord z P.val) e
      rw [Scheme.ord_mul ht hy,Scheme.ord_mul hs h] at hor
      have hh := (sectionTest hx (D := (N*m) • H) hy).mp hb P
      rw [Finsupp.smul_apply,nsmul_eq_mul] at hh
      rw [Nat.mul_add,Nat.cast_add] at hs'
      rw [Int.cast_natCast] at ht'
      unfold ord at *
      linarith [Int.floor_le (E P),show (Scheme.ord t P.val : ℝ) + Scheme.ord y P.val =
        Scheme.ord s P.val + (Scheme.ord x P.val : ℝ) by exact_mod_cast hor]
    exact ((sectionTest hx (D := E) h).mp ha Q).trans (add_le_add_right (hl Q hq) _)
  have hle := Nat.add_le_add (Submodule.finrank_mono h₁) (Submodule.finrank_mono h₂)
  rw [Submodule.finrank_sup_add_finrank_inf_eq,f.finrank_map_eq,g.finrank_map_eq,
    f.finrank_map_eq,Nat.add_comm (finrank k F)] at hle
  rw [dim_eq hx,dim_eq hx,dim_eq hx,dim_eq hx]
  exact hle

theorem growthBound (hx : IsNormal X.S) (hf : FiniteSections hx) (hm : Calibrated H S N)
    (he : BoundedBy E S m) (hd : BoundedBy D S m) (h : ∀ P, E P ≤ D P + u) :
    hZero E + S.card * hZero ((N*m) • H) ≤
      hZero D + S.card * hZero ((N*(m+u)) • H) := by
  suffices aux : ∀ R ⊆ S, (∀ P, P ∉ R → E P ≤ D P) →
      hZero E + R.card * hZero ((N*m) • H) ≤
        hZero D + R.card * hZero ((N*(m+u)) • H) from
    aux S le_rfl (fun P hp => by rw [he.out hp,hd.out hp])
  intro R
  induction R using Finset.induction_on generalizing E with
  | empty =>
    intro _ hl
    simp only [Finset.card_empty,zero_mul,add_zero]
    rw [dim_eq hx,dim_eq hx]
    have := hf D
    apply Submodule.finrank_mono
    intro x hE
    by_cases hz : x = 0
    · exact Or.inl hz
    exact (sectionTest hx hz).mpr fun P => ((sectionTest hx hz).mp hE P).trans
      (add_le_add_right (hl P (Finset.notMem_empty _)) _)
  | @insert P R hp ih =>
    intro hS hl
    let B := Finsupp.update E P (D P)
    have hb : BoundedBy B S m := by
      intro Q
      by_cases hq : Q = P
      · subst Q
        simpa [B,Finsupp.update_apply] using hd P
      simpa [B,Finsupp.update_apply,hq] using he Q
    have hb' (Q) (hq : Q ≠ P) : B Q = E Q := by simp [B,Finsupp.update_apply,hq]
    have hi := increment hx hf hm (hS (Finset.mem_insert_self _ _)) he
      (D := B) (u := u) (by simpa [B,Finsupp.update_apply] using h P) (fun Q hq => (hb' Q hq).ge)
    have hj := ih hb (fun Q => by
      by_cases hq : Q = P
      · simp [B,hq]
      rw [hb' Q hq]
      exact h Q) (Finset.insert_subset_iff.mp hS).2 (fun Q hQ => by
        by_cases hq : Q = P
        · simp [B,hq]
        rw [hb' Q hq]
        exact hl Q (by simp [hq,hQ]))
    rw [Finset.card_insert_of_notMem hp,Nat.succ_mul,Nat.succ_mul]
    omega

end BCHM.NV.Growth
end

/-! Normalized variation estimates on a fixed finite set of prime divisors. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module
open scoped Classical Topology
universe u
namespace BCHM.NV.Growth
variable {k : Type u} [Field k] {X : Variety k}

def rate (n m : ℕ) (D : Divisor X) : ℝ := (hZero D : ℝ) / (m : ℝ)^n

def Approaches (S : Finset (Prime X)) (f : ℕ → Divisor X) (D : Divisor X) : Prop :=
  (∀ m P, P ∉ S → f m P = 0) ∧
    ∀ P ∈ S, Tendsto (fun m : ℕ => f m P / m) atTop (𝓝 (D P))

def Inside (S : Finset (Prime X)) (M : ℝ) (D : Divisor X) : Prop :=
  ∀ P ∈ S, |D P| < M

def Control (X : Variety k) (n : ℕ) : Prop :=
  ∀ (S : Finset (Prime X)) (M : ℝ), 0 < M →
    ∃ c : ℝ → ℝ, Continuous c ∧ c 0 = 0 ∧ ∀ δ : ℝ, 0 < δ →
      ∀ (E D : Divisor X), Inside S M E → Inside S M D → (∀ P ∈ S, E P < D P + δ) →
        ∀ (f g : ℕ → Divisor X), Approaches S f E → Approaches S g D →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
            rate n m (f m) ≤ rate n m (g m) + c δ + ε

variable {n : ℕ} {S : Finset (Prime X)} {M : ℝ} {D E H : Divisor X}
variable {f g : ℕ → Divisor X}

theorem polynomialLimit {P : Polynomial ℚ} (hp : P.natDegree = n) (hl : 0 < P.leadingCoeff)
    (h : ∀ᶠ m : ℕ in atTop, P.eval (m : ℚ) = hZero (m • H)) :
    Tendsto (fun m => rate n m (m • H)) atTop (𝓝 (P.leadingCoeff : ℝ)) := by
  let Q := P.map (algebraMap ℚ ℝ)
  have h0 : P ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hl.ne'
  have hq : Q.degree = (Polynomial.X^n : Polynomial ℝ).degree := by
    unfold Q
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
      Polynomial.degree_eq_natDegree h0,hp,Polynomial.degree_X_pow]
  have ht := (Q.div_tendsto_atTop_leadingCoeff_div_of_degree_eq hq).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Q.leadingCoeff = (P.leadingCoeff : ℝ) := by
    unfold Q
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ ℝ).injective]
    simp
  rw [Polynomial.leadingCoeff_X_pow,hc,div_one] at ht
  apply ht.congr'
  filter_upwards [h] with m hm
  have e := Polynomial.eval_map_apply (p := P) (algebraMap ℚ ℝ) (m : ℚ)
  rw [hm,map_natCast,map_natCast] at e
  simp only [Function.comp_apply,Polynomial.eval_pow,Polynomial.eval_X,rate]
  exact congrArg (· / (m : ℝ)^n) e

theorem alongScale {l : ℝ} (h : Tendsto (fun m => rate n m (m • D)) atTop (𝓝 l))
    (a : ℕ → ℕ) {t : ℝ} (ht : 0 < t)
    (ha : Tendsto (fun m => (a m : ℝ) / m) atTop (𝓝 t)) :
    Tendsto (fun m => rate n m (a m • D)) atTop (𝓝 (t^n*l)) := by
  have hu : Tendsto a atTop atTop := by
    have hv := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).atTop_mul_const (half_pos ht)
    apply tendsto_atTop.2
    intro b
    filter_upwards [hv.eventually (eventually_ge_atTop (b : ℝ)),eventually_gt_atTop 0,
      ha.eventually (lt_mem_nhds (half_lt_self ht))] with m hm hm' hh
    have hu := (lt_div_iff₀ (Nat.cast_pos.mpr hm' : (0 : ℝ) < m)).mp hh
    rw [mul_comm] at hu
    exact_mod_cast (hm.trans hu.le)
  apply ((ha.pow n).mul (h.comp hu)).congr'
  filter_upwards [hu.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with m hm hm'
  simp only [rate,Function.comp_apply,div_pow]
  field_simp

theorem Approaches.bounded (h : Approaches S f D) (hi : Inside S M D) :
    ∀ᶠ m : ℕ in atTop, BoundedBy (f m) S (⌈M*m⌉₊+1) := by
  have hb : ∀ᶠ m : ℕ in atTop, ∀ P ∈ S, |f m P / m| < M :=
    S.finite_toSet.eventually_all.mpr fun P hP => (h.2 P hP).abs.eventually (gt_mem_nhds (hi P hP))
  filter_upwards [hb,eventually_gt_atTop 0] with m hm hm'
  intro P
  split_ifs with hP
  · have he : |f m P| ≤ (⌈M*m⌉₊ : ℝ) := by
      specialize hm P hP
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)] at hm
      exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < m)).mp hm).le.trans (Nat.le_ceil _)
    have hle := abs_le.mp he
    have hh : -((⌈M*m⌉₊ : ℕ) : ℤ) ≤ ⌊f m P⌋ := Int.le_floor.mpr (by push_cast;exact hle.1)
    have hh' : ⌊f m P⌋ ≤ ((⌈M*m⌉₊ : ℕ) : ℤ) := by
      exact_mod_cast (Int.floor_le _).trans hle.2
    omega
  exact h.1 m P hP

theorem control (hx : IsNormal X.S) (hf : FiniteSections hx) (ha : BB.AffineSystem H)
    {l : ℝ} (hlim : Tendsto (fun m => rate n m (m • H)) atTop (𝓝 l)) : Control X n := by
  intro S M hM
  obtain ⟨N,hN,hn⟩ := allMatches hx ha S
  let c := fun δ : ℝ => (S.card : ℝ) * ((N*(M+δ))^n*l - (N*M)^n*l)
  refine ⟨c,by unfold c;fun_prop,by simp [c],fun δ hδ E D he hd hg f g h₁ h₂ ε hε => ?_⟩
  let a (m : ℕ) := ⌈M*m⌉₊+1
  let u (m : ℕ) := ⌈δ*m⌉₊
  have ha : Tendsto (fun m : ℕ => (a m : ℝ) / m) atTop (𝓝 M) := by
    have hh := ((tendsto_nat_ceil_mul_div_atTop hM.le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun m : ℕ => (1 : ℝ) / m) atTop (𝓝 0))
    simpa [a,add_div] using hh
  have hu : Tendsto (fun m : ℕ => (u m : ℝ) / m) atTop (𝓝 δ) :=
    (tendsto_nat_ceil_mul_div_atTop hδ.le).comp tendsto_natCast_atTop_atTop
  have hA := alongScale hlim (fun m => N*a m) (t := N*M) (by positivity)
    (by simpa only [Nat.cast_mul,mul_div_assoc] using ha.const_mul (N : ℝ))
  have hB := alongScale hlim (fun m => N*(a m+u m)) (t := N*(M+δ)) (by positivity)
    (by simpa only [Nat.cast_mul,Nat.cast_add,mul_div_assoc,add_div] using (ha.add hu).const_mul (N : ℝ))
  have hcost := ((hB.sub hA).const_mul (S.card : ℝ)).eventually
    (gt_mem_nhds (show c δ < c δ + ε by linarith))
  have hgap : ∀ᶠ m : ℕ in atTop, ∀ P ∈ S, f m P / m < g m P / m + δ :=
    S.finite_toSet.eventually_all.mpr fun P hP =>
      (h₁.2 P hP).eventually_lt ((h₂.2 P hP).add_const δ) (hg P hP)
  filter_upwards [h₁.bounded he,h₂.bounded hd,hgap,hcost,eventually_gt_atTop 0] with m hf' hg' hgm hc hm
  have hmd (P) : f m P ≤ g m P + u m := by
    by_cases hp : P ∈ S
    · specialize hgm P hp
      rw [← sub_lt_iff_lt_add',← sub_div] at hgm
      exact sub_le_iff_le_add'.mp (((div_lt_iff₀ (by positivity : (0 : ℝ) < m)).mp hgm).le.trans
        (Nat.le_ceil _))
    rw [h₁.1 _ _ hp,h₂.1 _ _ hp,zero_add]
    positivity
  have hh := growthBound hx hf hn hf' hg' hmd
  have hb : (hZero (f m) : ℝ) + S.card*hZero ((N*a m) • H) ≤
      hZero (g m) + (S.card : ℝ)*hZero ((N*(a m+u m)) • H) := by exact_mod_cast hh
  have hb' := div_le_div_of_nonneg_right hb (show 0 ≤ (m : ℝ)^n by positivity)
  simp only [rate,add_div,mul_div_assoc] at hc hb' ⊢
  linarith

end BCHM.NV.Growth
end
