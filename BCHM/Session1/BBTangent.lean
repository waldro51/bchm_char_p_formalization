module

public import BCHM.Session1.BBObstruction
public import BCHM.Session1.BBRestriction
public import BCHM.Session1.BBVector
public import BCHM.Session1.PrincipalDegree
public import BCHM.Session3.ParameterForms
public import BCHM.Types.BendBreak
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Localization.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Infinitesimal coordinates on an affine chart of a projective embedding. -/
@[expose] public noncomputable section
open MvPolynomial KaehlerDifferential TrivSqZeroExt
open scoped Classical
universe u
namespace BCHM.BB

variable {k F R A : Type u} [Field k] [Field F] [Algebra k F]
    [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] {N n : ℕ}

def dualPair (a b : F) : TrivSqZeroExt F F := ⟨a,b⟩

private theorem dualTaylor (x v : Fin N → F) (p : MvPolynomial (Fin N) k) :
    (aeval (fun i => dualPair (x i) (v i)) p).snd =
      ∑ i, aeval x (pderiv i p) * v i := by
  let y := fun i => dualPair (x i) (v i)
  have he (q : MvPolynomial (Fin N) k) : (aeval y q).fst = aeval x q :=
    transportEval (fstHom k F F) y q
  change (aeval y p).snd = _
  induction p using MvPolynomial.induction_on with
  | C c => simp [algebraMap_eq_inl']
  | add p q hp hq =>
    rw [map_add,snd_add,hp,hq,← Finset.sum_add_distrib]
    simp only [map_add,add_mul]
  | mul_X p j hp =>
    rw [map_mul,aeval_X,snd_mul,he,hp]
    change aeval x p * v j + (∑ i, aeval x (pderiv i p) * v i) * x j = _
    simp only [pderiv_mul,map_add,map_mul,aeval_X,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      rw [pderiv_X_of_ne (Ne.symm hi),map_zero,mul_zero,zero_mul]
    · simp

variable [Algebra R A] [IsScalarTower k R A]

private theorem chartLift (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime A p]
    (w : Fin N → R) (hw : Function.Surjective (aeval (R := k) w))
    (i : Fin N) (hi : w i = 1)
    (g : A →ₐ[k] F) (y : Fin N → TrivSqZeroExt F F) (hyi : (y i).fst ≠ 0)
    (hy : ∀ j, (y j).fst = g (algebraMap R A (w j)) * (y i).fst)
    (hz : ∀ q : MvPolynomial (Fin N) k, (∃ d, ∀ a ∈ q.support, a.sum (fun _ t => t) = d) →
      aeval w q = 0 → aeval y q = 0) :
    ∃ f : A →ₐ[k] TrivSqZeroExt F F, (∀ a, (f a).fst = g a) ∧
      ∀ j, f (algebraMap R A (w j)) * y i = y j := by
  let v := (y i)⁻¹ • y
  have h1 : v i = 1 := TrivSqZeroExt.inv_mul_cancel hyi
  have he : RingHom.ker (aeval (R := k) w).toRingHom ≤
      RingHom.ker (aeval (R := k) v).toRingHom := by
    intro a ha
    obtain ⟨q,d,hq,h⟩ := homogeneousAt i a
    have hw' : aeval w q = 0 := (h R w hi).trans (RingHom.mem_ker.mp ha)
    apply RingHom.mem_ker.mpr
    change aeval v a = 0
    rw [← h _ v h1,show v = _ from rfl,scaleEquation hq,hz _ ⟨d,hq⟩ hw',mul_zero]
  let e := AlgHom.liftOfSurjective (aeval w) hw (aeval v) he
  have he' (a) : e (aeval w a) = aeval v a := AlgHom.liftOfSurjective_apply _ _ _ _ _
  have hf (a : R) : (e a).fst = g (algebraMap R A a) := by
    obtain ⟨q,rfl⟩ := hw a
    have h : fstHom k F F ∘ v = (g.comp (IsScalarTower.toAlgHom k R A)) ∘ w := by
      funext j
      change ((y i)⁻¹*y j).fst = g (algebraMap R A (w j))
      rw [fst_mul,fst_inv,hy j,mul_left_comm,inv_mul_cancel₀ hyi,mul_one]
    rw [he']
    exact (transportEval (fstHom k F F) v q).trans (by rw [h,← transportEval];rfl)
  have hw' (a : p.primeCompl) : IsUnit (e a) := by
    rw [isUnit_iff_isUnit_fst,hf]
    exact (IsLocalization.map_units A a).map g
  let f : A →ₐ[k] TrivSqZeroExt F F := IsLocalization.liftAlgHom hw'
  have h (a : R) : f (algebraMap R A a) = e a := IsLocalization.lift_eq _ _
  refine ⟨f,?_,fun j => ?_⟩
  · intro a
    have he : (fstHom k F F).comp f = g := by
      apply IsLocalization.algHom_ext p.primeCompl
      apply AlgHom.ext
      intro b
      change (f (algebraMap R A b)).fst = g (algebraMap R A b)
      rw [h,hf]
    exact DFunLike.congr_fun he a
  · have hh := he' (X j)
    rw [aeval_X,aeval_X] at hh
    rw [h,hh]
    change (y i)⁻¹ * y j * y i = y j
    rw [mul_right_comm,TrivSqZeroExt.inv_mul_cancel hyi,one_mul]

section
variable [Algebra A F] [IsScalarTower k A F]

private def asDerivative (f : A →ₐ[k] TrivSqZeroExt F F)
    (h : ∀ a, (f a).fst = algebraMap A F a) : Derivation k A F where
  toFun a := (f a).snd
  map_add' := by intro a b;rw [map_add,snd_add]
  map_smul' := by intro c a;rw [map_smul,snd_smul];rfl
  map_one_eq_zero' := by change (f 1).snd = _; rw [map_one,snd_one]
  leibniz' := by
    intro a b
    change (f (a*b)).snd = a • (f b).snd + b • (f a).snd
    rw [map_mul,snd_mul,h,h,Algebra.smul_def a,Algebra.smul_def b]
    change _ + (f a).snd * _ = _
    rw [mul_comm (f a).snd];rfl

private def asDual (d : Derivation k A F) : A →ₐ[k] TrivSqZeroExt F F where
  toFun a := ⟨algebraMap A F a,d a⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero d)
  map_one' := TrivSqZeroExt.ext (map_one _) d.map_one_eq_zero
  map_add' a b := TrivSqZeroExt.ext (map_add _ a b) (map_add d a b)
  map_mul' a b := by
    apply TrivSqZeroExt.ext (map_mul _ a b)
    change d (a*b) = algebraMap A F a * d b + d a * algebraMap A F b
    rw [d.leibniz,Algebra.smul_def,Algebra.smul_def,mul_comm (d a)]
  commutes' c := TrivSqZeroExt.ext (IsScalarTower.algebraMap_apply k A F c).symm
    (d.map_algebraMap c)

private theorem chartExt (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime A p]
    (w : Fin N → R) (hw : Function.Surjective (aeval (R := k) w))
    (d : Derivation k A F) (h : ∀ j, d (algebraMap R A (w j)) = 0) :
    ∀ a, d a = 0 := by
  have he : asDual d = asDual (0 : Derivation k A F) := by
    apply IsLocalization.algHom_ext p.primeCompl
    apply AlgHom.ext
    intro a
    obtain ⟨q,rfl⟩ := hw a
    rw [transportEval,transportEval]
    apply congrArg (fun z : Fin N → TrivSqZeroExt F F => aeval z q)
    funext j
    apply TrivSqZeroExt.ext
    · rfl
    exact h j
  exact fun a => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun he a)

end

def coneCoordinates (x : Fin N → F) (i : Fin N) (c : Fin N → Fin n → F) :
    (Fin (n+1) → F) →ₗ[F] (Fin N → F) where
  toFun u j := x j * u 0 + x i * ∑ l, c j l * u l.succ
  map_add' := by
    intro u v
    funext j
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro a u
    funext j
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,
      show ∀ b z : F, b * (a * z) = a * (b * z) by intros; ring,← Finset.mul_sum]
    ring

private theorem basisDerivative [Algebra A F] [IsScalarTower k A F]
    (e : Module.Basis (Fin n) A (KaehlerDifferential k A))
    {s : Fin n → A} (hs : ∀ i, e i = D k A (s i))
    (d : Derivation k A F) (a : A) :
    d a = ∑ j, algebraMap A F (e.repr (D k A a) j) * d (s j) := by
  have h := congrArg d.liftKaehlerDifferential (e.sum_repr (D k A a))
  simp only [map_sum,map_smul,hs,Derivation.liftKaehlerDifferential_comp_D,
    Algebra.smul_def] at h
  exact h.symm

set_option maxHeartbeats 800000 in
theorem coneChart (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime A p]
    (w : Fin N → R) (hw : Function.Surjective (aeval (R := k) w))
    (i : Fin N) (hi : w i = 1)
    (g : A →ₐ[k] F) (x : Fin N → F) (hxi : x i ≠ 0)
    (hx : ∀ j, x j = g (algebraMap R A (w j)) * x i)
    (e : Module.Basis (Fin n) A (KaehlerDifferential k A))
    (s : Fin n → A) (hs : ∀ i, e i = D k A (s i)) :
    let v := coneCoordinates x i fun j l => g (e.repr (D k A (algebraMap R A (w j))) l)
    Function.Injective v ∧
    (∀ t, ∀ q : MvPolynomial (Fin N) k, (∃ d, ∀ a ∈ q.support, a.sum (fun _ z => z) = d) →
      aeval w q = 0 → aeval (fun j => dualPair (x j) (v t j)) q = 0) ∧
    (∀ y : Fin N → F, (∀ q : MvPolynomial (Fin N) k,
      (∃ d, ∀ a ∈ q.support, a.sum (fun _ z => z) = d) →
      aeval w q = 0 → aeval (fun j => dualPair (x j) (y j)) q = 0) →
      ∃ t, v t = y) := by
  intro v
  letI := g.toAlgebra
  haveI : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  let d := fun t : Fin (n+1) → F =>
    (e.constr A (fun l => t l.succ)).compDer (D k A)
  have hd (t : Fin (n+1) → F) (l : Fin n) : d t (s l) = t l.succ := by
    change e.constr A (fun l => t l.succ) (D k A (s l)) = _
    rw [← hs,Module.Basis.constr_basis]
  have ht (t : Fin (n+1) → F) (j : Fin N) :
      v t j = x j * t 0 + d t (algebraMap R A (w j)) * x i := by
    rw [basisDerivative e hs,mul_comm _ (x i)]
    simp only [hd];rfl
  refine ⟨?_,?_,?_⟩
  · apply (injective_iff_map_eq_zero v).mpr
    intro t htt
    have hzero (j : Fin N) := (ht t j).symm.trans (congrFun htt j)
    have hh : t 0 = 0 := by
      simpa [hi,hxi] using hzero i
    have h1 := chartExt p w hw (d t) (fun j => by simpa [hh,hxi] using hzero j)
    exact funext (Fin.cases hh (fun l => (hd t l).symm.trans (h1 _)))
  · rintro t q ⟨m,hm⟩ hq
    let a : TrivSqZeroExt F F := ⟨x i,x i*t 0⟩
    let f := (asDual (d t)).comp (IsScalarTower.toAlgHom k R A)
    have he : (fun j => dualPair (x j) (v t j)) = a • (f ∘ w) := by
      funext j
      apply TrivSqZeroExt.ext
      · exact (hx j).trans (mul_comm _ _)
      change v t j = x i * d t (algebraMap R A (w j)) + x i * t 0 * g (algebraMap R A (w j))
      rw [ht,hx j]
      ring
    rw [he,scaleEquation hm a (f ∘ w),← transportEval,hq,map_zero,mul_zero]
  · intro y hy
    obtain ⟨f,hf,h⟩ := chartLift p w hw i hi g (fun j => dualPair (x j) (y j)) hxi hx hy
    let δ := asDerivative f hf
    refine ⟨Fin.cons (y i / x i) (fun j => δ (s j)),funext fun j => ?_⟩
    rw [ht,basisDerivative e hs]
    simp only [hd,Fin.cons_succ,Fin.cons_zero,← basisDerivative e hs δ]
    have he := congrArg TrivSqZeroExt.snd (h j)
    rw [snd_mul,hf] at he
    change g (algebraMap R A (w j)) * y i + δ (algebraMap R A (w j)) * x i = y j at he
    rw [hx j,mul_assoc,mul_div_cancel₀ _ hxi]
    exact he

theorem jacobianCriterion (x y : Fin N → F) (q : MvPolynomial (Fin N) k) :
    aeval (fun j => dualPair (x j) (y j)) q = 0 ↔
      aeval x q = 0 ∧ (∑ i, aeval x (pderiv i q) * y i) = 0 := by
  rw [← dualTaylor]
  have h : (aeval (fun j => dualPair (x j) (y j)) q).fst = aeval x q :=
    transportEval (fstHom k F F) _ _
  rw [← h]
  exact ⟨fun e => by rw [e];exact ⟨rfl,rfl⟩,fun h => TrivSqZeroExt.ext h.1 h.2⟩

end BCHM.BB
end

/-! Bases of differentials and their transition determinants. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.BB
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}

private theorem differentialBasis {R K : Type u} [CommRing R] [Field K]
    [Algebra k R] [Algebra k K] [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K]
    (s : Fin n → R) (hs : Submodule.span R (Set.range fun i => D k R (s i)) = ⊤)
    (hd : Module.finrank K (⋀[K]^n (KaehlerDifferential k K)) = 1) :
    ∃ e : Module.Basis (Fin n) R (KaehlerDifferential k R), ∀ i, e i = D k R (s i) := by
  have h := generator_nonzero s hs hd
  have hi : LinearIndependent K (fun i => D k K (algebraMap R K (s i))) :=
    of_not_not fun hn => h (AlternatingMap.map_linearDependent _ _ hn)
  have hi' : LinearIndependent R (fun i => D k R (s i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have ht := congrArg (KaehlerDifferential.map k k R K) hc
    simp only [map_zero,map_sum,map_smul,map_D,Algebra.smul_def] at ht
    have hz := Fintype.linearIndependent_iff.mp hi (fun i => algebraMap R K (c i))
      (by simpa only [algebraMap_smul] using ht) i
    exact (IsFractionRing.injective R K) (hz.trans (map_zero _).symm)
  exact ⟨Module.Basis.mk hi' hs.ge,fun i => Module.Basis.mk_apply _ _ _⟩

theorem parameterBasis [PerfectField k] (hn : IsNormal X.S)
    (hd : topologicalKrullDim X.S = n) (x : X.S) (hx : IsRegularLocalRing (X.S.presheaf.stalk x))
    (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)) (hω : ω ≠ 0)
    {K : Divisor X} (hk : ∀ P, ∃ m : ℤ, K P = (m : ℝ) ∧ IsLeast (frameOrders P ω) (-m)) :
    letI := X.stalkScalars x
    ∃ (s : Fin n → X.S.presheaf.stalk x)
      (e : Module.Basis (Fin n) (X.S.presheaf.stalk x)
        (KaehlerDifferential k (X.S.presheaf.stalk x))) (f : X.F),
      (∀ i, e i = D k _ (s i)) ∧ f ≠ 0 ∧ LocalEquation K x f⁻¹ ∧
      exteriorPower.ιMulti X.F n
        (fun i => D k X.F (algebraMap _ X.S.functionField (s i))) = f • ω := by
  letI := X.stalkScalars x
  let R := X.S.presheaf.stalk x
  have : IsScalarTower k R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  let I := maximalIdeal R
  obtain ⟨S,hcard,hS⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank I.fg_of_isNoetherianRing
  let t := fun i : Fin S.card => (S.equivFin.symm i).val
  have ht : Ideal.span (Set.range t) = I := by
    rw [← hS]
    exact congrArg (Ideal.span) ((S.equivFin.symm.surjective.range_comp Subtype.val).trans
      (Subtype.range_coe_subtype))
  have hr : ringKrullDim R = S.card := by
    rw [hcard,IsRegularLocalRing.spanFinrank_maximalIdeal]
  obtain ⟨s,_,_,hs⟩ := X.parameters x hd t hr ht
  obtain ⟨e,he⟩ := differentialBasis s hs (X.topLine n hd)
  have hw := generator_nonzero s hs (X.topLine n hd)
  obtain ⟨f,hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hd) hω
    (y := exteriorPower.ιMulti X.F n (fun i => D k X.F (algebraMap R X.S.functionField (s i))))
  have hf0 : f ≠ 0 := fun h => hw (by rw [← hf,h,zero_smul])
  exact ⟨s,e,f,he,hf0,canonicalParameterEquation hn x s hs ω hω hk hf0 hf.symm,hf.symm⟩


theorem canonicalDet [IsAlgClosed k] (hn : IsNormal X.S)
    (C : Curve X) {K : Divisor X} {d : ℝ} (hk : CanonicalDegree C K (-d))
    {t : X.F} (ht : LocalEquation K (C.f (genericPoint C.T.S)) t) :
    ∃ L : Divisor C.T, Session1.total C.T L = d ∧
      ∀ P : Prime C.T, ∀ a, LocalEquation K (C.f P.val) a →
      ∀ b, RestrictsFunction C.f (t/a) b → b ≠ 0 ∧ L P = (ord P b : ℝ) := by
  obtain ⟨_,_,r,D,hr,hd,h⟩ := hk
  obtain ⟨u,hu,hu0⟩ := restrict_ratio hn ht hr
  obtain ⟨U,hU,_⟩ := principalExists u hu0
  refine ⟨U-D,?_,fun P a ha b hb => ?_⟩
  · rw [map_sub,degree_principal C hU,total_eq,← hd,zero_sub,neg_neg]
  obtain ⟨V,hv,h0⟩ := ha
  have hv' : C.f (genericPoint C.T.S) ∈ V :=
    (genericPoint_specializes _).mem_open (C.f ⁻¹ᵁ V).isOpen hv
  obtain ⟨z,hz,hz0⟩ := restrict_ratio hn ⟨V,hv',h0⟩ hr
  have he := restrict_mul hb hz
  rw [div_mul_div_cancel₀ h0.1] at he
  have he' := restrict_unique hu he
  have hb0 : b ≠ 0 := left_ne_zero_of_mul (he' ▸ hu0)
  obtain ⟨w,v,hw,hv'',hv0,hD⟩ := h P
  refine ⟨hb0,?_⟩
  rw [Finsupp.sub_apply,hU.2,hD,order_agreement hn P hw ⟨V,hv,h0⟩ h0.1 hv'' hz hz0,
    he',ord,ord,ord,Scheme.ord_mul hb0 hz0,Int.cast_add,add_sub_cancel_right]

end BCHM.BB
end

/-! Change of tangent coordinates includes the scalar coordinate on the cone.
The transition determinant is unchanged by adjoining this direction. -/
@[expose] public noncomputable section
open KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.BB
variable {k F A R : Type u} [Field k] [Field F] [Algebra k F] [CommRing A] [CommRing R]
  [Algebra k A] [Algebra k R] {n N : ℕ}

def coneChange (M : Matrix (Fin n) (Fin n) F) (v : Fin n → F) :
    Matrix (Fin (n+1)) (Fin (n+1)) F :=
  Matrix.of (Fin.cons (Fin.cons 1 v) (fun i => Fin.cons 0 (M i)))

theorem coneChange_det (M : Matrix (Fin n) (Fin n) F) (v : Fin n → F) :
    (coneChange M v).det = M.det := by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  have h : (coneChange M v).submatrix (0 : Fin (n+1)).succAbove Fin.succ = M := by
    ext i j; simp [coneChange,Fin.succAbove_zero]
  rw [h]
  simp [coneChange]

theorem coneChange_zero (M : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (u : Fin (n+1) → F) :
    (coneChange M v).mulVec u 0 = u 0 + ∑ i, v i * u i.succ := by
  simp [Matrix.mulVec,dotProduct,coneChange,Fin.sum_univ_succ]

theorem coneChange_succ (M : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (u : Fin (n+1) → F) (j : Fin n) :
    (coneChange M v).mulVec u j.succ = ∑ i, M j i * u i.succ := by
  simp [Matrix.mulVec,dotProduct,coneChange,Fin.sum_univ_succ]

def differentialMatrix (e : Module.Basis (Fin n) A (KaehlerDifferential k A))
    (z : Fin N → A) : Matrix (Fin N) (Fin n) A :=
  Matrix.of fun j l => e.repr (D k A (z j)) l

variable [Algebra R A] [IsScalarTower k R A]

private theorem differentialChain (e : Module.Basis (Fin n) A (KaehlerDifferential k A))
    (d : Module.Basis (Fin n) R (KaehlerDifferential k R)) (s : Fin n → R)
    (hs : ∀ i, d i = D k R (s i)) (a : R) (l : Fin n) :
    e.repr (D k A (algebraMap R A a)) l =
      ∑ j, algebraMap R A (d.repr (D k R a) j) *
        e.repr (D k A (algebraMap R A (s j))) l := by
  have h := congrArg (KaehlerDifferential.map k k R A) (d.sum_repr (D k R a))
  simp only [map_sum,map_smul,hs,KaehlerDifferential.map_D] at h
  rw [← h,map_sum,Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← IsScalarTower.algebraMap_smul A,map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem coneChain (g : A →ₐ[k] F) (x : Fin N → F) (i j : Fin N)
    (z : Fin N → A) (w : Fin N → R)
    (h : ∀ l, z l = algebraMap R A (w l) * z j)
    (hx : ∀ l, x l = g (z l) * x i) (hxj : x j ≠ 0)
    (e : Module.Basis (Fin n) A (KaehlerDifferential k A))
    (d : Module.Basis (Fin n) R (KaehlerDifferential k R)) (s : Fin n → R)
    (hs : ∀ l, d l = D k R (s l)) :
    let g' := g.comp (IsScalarTower.toAlgHom k R A)
    let M := (differentialMatrix e (algebraMap R A ∘ s)).map g.toRingHom
    let c := (differentialMatrix e z).map g.toRingHom
    let c' := (differentialMatrix d w).map g'.toRingHom
    let v := fun l => x i / x j * c j l
    ∀ u, coneCoordinates x i c u =
      coneCoordinates x j c' ((coneChange M v).mulVec u) := by
  intro g' M c c' v u
  have he (a : Fin N) (l : Fin n) :
      x i * c a l = x a * v l + x j * ∑ b, c' a b * M b l := by
    have hex : c a l = g (algebraMap R A (w a)) * c j l +
        g (z j) * ∑ b, c' a b * M b l := by
      change g (e.repr (D k A (z a)) l) = _
      rw [h a,Derivation.leibniz,map_add,map_smul,map_smul,Finsupp.add_apply,
        Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
        differentialChain e d s hs,map_add,map_mul,map_mul,map_sum]
      simp only [map_mul];rfl
    rw [hex]
    have ha : x a = g (algebraMap R A (w a)) * x j := by
      rw [hx a,h a,map_mul,mul_assoc,← hx j]
    have hb : g (z j) * x i = x j := (hx j).symm
    unfold v
    rw [ha,mul_add,show x i * (g (z j) * _) = x j * _ by rw [← mul_assoc,mul_comm (x i),hb]]
    congr 1
    field_simp
  funext a
  change x a * u 0 + x i * (∑ l, c a l * u l.succ) =
    x a * (coneChange M v).mulVec u 0 + x j * ∑ b, c' a b * (coneChange M v).mulVec u b.succ
  rw [coneChange_zero,mul_add,add_assoc]
  congr 1
  simp only [coneChange_succ,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun b l => x j * (c' a b * (M b l * u l.succ))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc,he,add_mul]
  simp only [mul_assoc,Finset.sum_mul,Finset.mul_sum]

end BCHM.BB
end

/-! Restriction of canonical frames to curves. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.BB
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {n N : ℕ}

private theorem wedgeMatrix {F : Type u} [Field F] [Algebra k F]
    (x : Fin n → F) (c : Fin n → Fin n → F) :
    exteriorPower.ιMulti F n (fun i => ∑ j, c i j • D k F (x j)) =
      (Matrix.of c).det • exteriorPower.ιMulti F n (fun j => D k F (x j)) := by
  let e := Pi.basisFun F (Fin n)
  let v := fun i => D k F (x i)
  let f := (exteriorPower.ιMulti F n).compLinearMap (e.constr F v)
  have he : f e = exteriorPower.ιMulti F n v := by simp [f, Function.comp_def, v]
  have hf : f = e.det.smulRight (f e) := by
    refine Module.Basis.ext_alternating e fun i h => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (e ∘ σ) = (e.det.smulRight (f e)) (e ∘ σ)
    simp [AlternatingMap.map_perm,Module.Basis.det_self]
  have hc : f c = (Matrix.of c).det • exteriorPower.ιMulti F n v := by
    conv_lhs => rw [hf]
    simp only [AlternatingMap.smulRight_apply,he]
    rw [show e.det c = _ from Pi.basisFun_det_apply c]
  change exteriorPower.ιMulti F n _ = _ at hc
  convert hc using 2
  ext i
  change _ = e.constr F v (c i)
  rw [Module.Basis.constr_apply_fintype]
  simp [e,v]

private theorem differentialDet {A F : Type u} [Field F] [CommRing A]
    [Algebra k A] [Algebra k F] [Algebra A F] [IsScalarTower k A F]
    (e : Module.Basis (Fin n) A (KaehlerDifferential k A))
    (s : Fin n → A) (hs : ∀ i, e i = D k A (s i)) (z : Fin n → A) :
    exteriorPower.ιMulti F n (fun i => D k F (algebraMap A F (z i))) =
      algebraMap A F (differentialMatrix e z).det •
        exteriorPower.ιMulti F n (fun i => D k F (algebraMap A F (s i))) := by
  have h (i) := congrArg (KaehlerDifferential.map k k A F) (e.sum_repr (D k A (z i)))
  simp only [map_sum,map_smul,hs,KaehlerDifferential.map_D] at h
  have he : (fun i => D k F (algebraMap A F (z i))) =
      fun i => ∑ j, algebraMap A F ((differentialMatrix e z) i j) •
        D k F (algebraMap A F (s j)) := by
    funext i
    simp only [algebraMap_smul]
    exact (h i).symm
  rw [he,RingHom.map_det]
  exact wedgeMatrix (fun i => algebraMap A F (s i)) _

def chartStalk (C : Curve X) :
    letI := X.stalkScalars (C.f (genericPoint C.T.S))
    X.S.presheaf.stalk (C.f (genericPoint C.T.S)) →ₐ[k] C.T.F :=
  letI := X.stalkScalars (C.f (genericPoint C.T.S))
  let η := genericPoint C.T.S
  { (C.f.stalkMap η).hom with
    commutes' := fun c => by
      let t := (Scheme.ΓSpecIso (.of k)).inv c
      refine (C.f.germ_stalkMap_apply ⊤ η (Opens.mem_top _) (X.toSpec.appTop t)).trans ?_
      change _ = C.T.S.germToFunctionField ⊤ (C.T.toSpec.appTop t)
      rw [← C.overK,Scheme.Hom.comp_appTop]
      rfl }

set_option maxHeartbeats 1200000 in
theorem tangentAt [IsAlgClosed k] (C : Curve X)
    (D : Divisor C.T) (x : Fin N → C.T.F) (hx : ∀ l, x l ∈ sectionSpace C.normal D)
    (i : Fin N) (z : Fin N → X.S.presheaf.stalk (C.f (genericPoint C.T.S)))
    (hxi : ∀ j, x j = chartStalk C (z j) * x i)
    (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)) (hω : ω ≠ 0)
    (s : Fin n → X.S.presheaf.stalk (C.f (genericPoint C.T.S)))
    (e : letI := X.stalkScalars (C.f (genericPoint C.T.S))
         Module.Basis (Fin n) (X.S.presheaf.stalk (C.f (genericPoint C.T.S)))
           (KaehlerDifferential k (X.S.presheaf.stalk (C.f (genericPoint C.T.S)))))
    (he : letI := X.stalkScalars (C.f (genericPoint C.T.S)); ∀ l, e l = KaehlerDifferential.D k _ (s l))
    {a : X.F} (ha : a ≠ 0)
    (hs : exteriorPower.ιMulti X.F n
      (fun l => KaehlerDifferential.D k X.F (algebraMap _ X.S.functionField (s l))) = a • ω)
    (P : Prime C.T) (j : Fin N) (w : Fin N → X.S.presheaf.stalk (C.f P.val))
    (hw : ∀ l, algebraMap _ X.S.functionField (z l) =
      algebraMap _ X.S.functionField (w l) * algebraMap _ X.S.functionField (z j))
    (hxj : x j ≠ 0)
    (t : Fin n → X.S.presheaf.stalk (C.f P.val))
    (d : letI := X.stalkScalars (C.f P.val)
         Module.Basis (Fin n) (X.S.presheaf.stalk (C.f P.val))
           (KaehlerDifferential k (X.S.presheaf.stalk (C.f P.val))))
    (hd : letI := X.stalkScalars (C.f P.val); ∀ l, d l = KaehlerDifferential.D k _ (t l))
    {b : X.F} (hb : b ≠ 0)
    (ht : exteriorPower.ιMulti X.F n
      (fun l => KaehlerDifferential.D k X.F (algebraMap _ X.S.functionField (t l))) = b • ω) :
    letI := X.stalkScalars (C.f (genericPoint C.T.S))
    let c := (differentialMatrix e z).map (chartStalk C).toRingHom
    ∃ T : Matrix (Fin (n+1)) (Fin (n+1)) C.T.F,
      RestrictsFunction C.f (a⁻¹ / b⁻¹) T.det ∧
      ∀ u, (∀ l, T.mulVec u l ∈ atPoint C P) →
        ∀ l, coneCoordinates x i c u l ∈ sectionAt C P D := by
  let η := genericPoint C.T.S
  let A := X.S.presheaf.stalk (C.f η)
  let R := X.S.presheaf.stalk (C.f P.val)
  letI := X.stalkScalars (C.f η)
  letI := X.stalkScalars (C.f P.val)
  have hP : η ⤳ P.val := genericPoint_specializes _
  have hA := C.f.base.hom.map_specializes hP
  letI := (X.S.presheaf.stalkSpecializes hA).hom.toAlgebra
  haveI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun v =>
    (TopCat.Presheaf.germ_stalkSpecializes_apply X.S.presheaf (Opens.mem_top _) hA _).symm
  haveI : IsScalarTower k A X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _).symm
  have hrel (r : R) : algebraMap A X.S.functionField (algebraMap R A r) =
      algebraMap R X.S.functionField r :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (X.S.presheaf.stalkSpecializes_comp (genericPoint_specializes (C.f η)) hA)) r
  let M := differentialMatrix e (algebraMap R A ∘ t)
  let g := chartStalk C
  let M' := M.map g.toRingHom
  let c := (differentialMatrix e z).map g.toRingHom
  let v := fun l => x i / x j * c j l
  refine ⟨coneChange M' v,?_,fun u hu l => ?_⟩
  · rw [coneChange_det]
    have hdet := differentialDet (F := X.S.functionField) e s he (algebraMap R A ∘ t)
    have ht' : exteriorPower.ιMulti X.F n (fun i => KaehlerDifferential.D k X.F
        (algebraMap A X.S.functionField ((algebraMap R A ∘ t) i))) = b • ω := by
      simpa only [Function.comp_apply,hrel] using ht
    rw [ht',hs,smul_smul] at hdet
    have hratio : b = algebraMap A X.S.functionField M.det * a := smul_left_injective X.F hω hdet
    refine ⟨M.det,?_,?_⟩
    · rw [inv_div_inv,eq_div_iff ha]
      exact hratio.symm
    · exact RingHom.map_det _ _
  have heq (l) : z l = algebraMap R A (w l) * z j := by
    apply IsFractionRing.injective A X.S.functionField
    rw [map_mul,hrel,hw]
  rw [coneChain g x i j z w heq hxi hxj e d t hd u]
  let g' := g.comp (IsScalarTower.toAlgHom k R A)
  let c' := (differentialMatrix d w).map g'.toRingHom
  let u' := (coneChange M' v).mulVec u
  change x l * u' 0 + x j * (∑ q, c' l q * u' q.succ) ∈ _
  have hx' (l) := (section_all C).mp (hx l) P
  refine add_mem (sectionAt_integral C (hx' _) (hu _))
    (sectionAt_integral C (hx' _) ((atPoint C P).sum_mem fun q _ => mul_mem ?_ (hu _)))
  exact ⟨_,(C.f.stalkSpecializes_stalkMap_apply _ _ hP _).symm⟩

end BCHM.BB
end
