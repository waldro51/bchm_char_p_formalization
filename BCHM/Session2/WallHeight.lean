module

public import BCHM.Session2.TraceSheaf
public import BCHM.Types.Comparison
import BCHM.Session3.SmallModel
public import BCHM.Session2.BundleChart
import BCHM.Session2.Primitive
import BCHM.Session2.InitialForm
import BCHM.Session2.Residues
import BCHM.Session2.LocalOrders
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! A prime on the affine bundle chart cannot lie over a set of codimension
two. Otherwise a simple pole along it could be removed by every function
vanishing at the image. The coefficient test then removes the pole itself. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Primitive Frobenius
variable {k : Type u} [Field k] {X : Variety k} {N : Divisor X} (R : Bundle N)
  {Q : Prime R.T} {V : X.S.affineOpens}

theorem restrictValue (a : X.F) (y : R.T.S) (u : X.S.presheaf.stalk (R.π y))
    (hu : algebraMap _ X.S.functionField u = a) :
    algebraMap _ R.T.S.functionField ((R.π.stalkMap y).hom u) = R.ι a := by
  rw [← hu]
  exact restrictUnique (Session1.restrict_germ _ _ _) (R.pull _)

theorem removable (hy : Q.val ∈ R.U₀) (hv : R.π Q.val ∈ V.val)
    (hc : 1 < Order.coheight (R.π Q.val)) {f : R.T.F} (hf : f ≠ 0)
    (ho : ∀ P : Prime R.T, P.val ∈ R.U₀ ⊓ R.π ⁻¹ᵁ V.val → 0 ≤ (ord P f:ℝ) + Q.divisor P)
    (z : X.S) (hz : z ∈ V.val) (hd : Order.coheight z ≤ 1) :
    ∃ (a : X.F) (p : Polynomial X.F), a ≠ 0 ∧ (∀ P : Prime X, P.val = z → ord P a = 0) ∧
      R.ev p = R.ι a * f ∧ ∀ i : ℕ, On (i • N) V.val (p.coeff i) := by
  let U : X.S.Opens := ⟨(closure {R.π Q.val})ᶜ,isClosed_closure.isOpen_compl⟩
  have hu : z ∈ U := fun h => hc.not_ge
    ((Order.coheight_anti (Scheme.le_iff_specializes.mpr
      (specializes_iff_mem_closure.mpr h))).trans hd)
  obtain ⟨b,hb,hz'⟩ := V.property.exists_basicOpen_le (V := U) ⟨z,hu⟩ hz
  have hb₀ : b ≠ 0 := by intro h;rw [h,Scheme.basicOpen_zero] at hz';exact hz'.elim
  have : Nonempty V.val := ⟨⟨z,hz⟩⟩
  let a := X.S.germToFunctionField V.val b
  have ha₀ : a ≠ 0 := (map_ne_zero_iff _ (X.S.germToFunctionField_injective _)).mpr hb₀
  have hr (y : R.T.S) (hy : R.π y ∈ V.val) :
      algebraMap _ R.T.S.functionField ((R.π.stalkMap y).hom
        (X.S.presheaf.germ V.val _ hy b)) = R.ι a :=
    restrictValue R a y _ (X.S.algebraMap_germ_eq_germToFunctionField hy _)
  have h₀ := (map_ne_zero R.ι).mpr ha₀
  have hp : 1 ≤ ord Q (R.ι a) := by
    apply (atPrime R.normal h₀).mp
    refine ⟨_,?_,hr _ hv⟩
    intro e
    have h := (X.S.mem_basicOpen b _ hv).mpr
      (IsLocalHom.map_nonunit (f := (R.π.stalkMap Q.val).hom) _ e)
    exact hb h (subset_closure (Set.mem_singleton _))
  have hreg : ∀ y ∈ R.U₀, R.π y ∈ V.val → Reg y (R.ι a * f) := by
    intro y hy hv
    apply regOfLocal R.normal
    refine .inr fun P hP => ?_
    have hO := ho P (hP.mem_open (R.U₀ ⊓ R.π ⁻¹ᵁ V.val).isOpen ⟨hy,hv⟩)
    rw [Finsupp.zero_apply,add_zero,ord,Scheme.ord_mul h₀ hf]
    apply Int.cast_nonneg
    by_cases h : Q = P
    · subst P
      simp [Prime.divisor] at hO
      change 0 ≤ ord Q (R.ι a) + ord Q f
      have ht : -1 ≤ ord Q f := by exact_mod_cast (show (-1:ℝ) ≤ ord Q f by linarith)
      omega
    rw [show Q.divisor P = 0 by simp [Prime.divisor,h],add_zero] at hO
    exact add_nonneg (nonnegative (show Reg y (R.ι a) from ⟨_,hr y hv⟩) hP) (by
      change 0 ≤ ord P f
      exact_mod_cast hO)
  obtain ⟨p,hp,hp'⟩ := R.polynomialOn V inferInstance _ hreg
  refine ⟨a,p,ha₀,fun P hP => ?_,hp,hp'⟩
  subst z
  exact Scheme.ord_eq_zero_of_mem_basicOpen (U := V.val) ⟨P.val,hz⟩ hz'

theorem chartHeight (Q : Prime R.T) (hy : Q.val ∈ R.U₀) :
    Order.coheight (R.π Q.val) ≤ 1 := by
  by_contra! hc
  obtain ⟨A,hA,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (R.π Q.val))
  let V : X.S.affineOpens := ⟨A,hA⟩
  have : Nonempty V.val := ⟨⟨_,hv⟩⟩
  obtain ⟨f,hf,ho,hQ⟩ := Session3.Models.exact_order R.normal _ (R.plus V inferInstance).1
    Q ⟨hy,hv⟩ Q.divisor 1 (by simp [Prime.divisor])
  have hη : genericPoint X.S ∈ V.val :=
    (genericPoint_specializes _).mem_open A.isOpen hv
  obtain ⟨a,p,ha,_,hp,_⟩ := removable R (V := V) hy hv hc hf ho _ hη
    (by rw [show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _];simp)
  let v := Polynomial.C a⁻¹ * p
  have hv' : R.ev v = f := by
    rw [show R.ev v = _ from map_mul R.ev _ _,hp,
      show R.ev (Polynomial.C a⁻¹) = R.ι a⁻¹ by simp [Bundle.ev],
      map_inv₀,inv_mul_cancel_left₀ ((map_ne_zero _).mpr ha)]
  have hcoeff (i : ℕ) : On (i • N) V.val (v.coeff i) := by
    intro x hx
    by_cases hz : v.coeff i = 0
    · exact .inl hz
    refine .inr fun P hP => ?_
    have hP' := hP.mem_open V.val.isOpen hx
    obtain ⟨b,q,hb,he,hq,hq'⟩ := removable R (V := V) hy hv hc hf ho P.val hP' P.property.le
    have heq : Polynomial.C b * v = q := by
      apply R.ev_injective
      rw [map_mul,hv',hq]
      simp [Bundle.ev]
    have hs := hq' i P.val hP'
    rw [← heq,Polynomial.coeff_C_mul] at hs
    have hu := hs.resolve_left (mul_ne_zero hb hz) P (specializes_refl _)
    rw [ord,Scheme.ord_mul hb hz,show X.S.ord b P.val = 0 from he _ rfl,zero_add] at hu
    exact hu
  have hr : Reg Q.val f := by
    rw [← hv',Bundle.ev,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range]
    exact (InitialForm.germs Q.val).sum_mem (fun i _ => R.monomialOn V inferInstance i _
      (hcoeff i) Q.val hy hv)
  have h := nonnegative hr (P := Q) (specializes_refl _)
  have h' : 0 ≤ (ord Q f:ℝ) := by exact_mod_cast h
  rw [show Q.divisor Q = 1 by simp [Prime.divisor]] at hQ
  linarith

end BCHM.Comparison.WallChart
end
