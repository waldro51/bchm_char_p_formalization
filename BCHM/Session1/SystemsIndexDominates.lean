module

public import BCHM.Session1.SystemsIndexSeries
public import BCHM.Session1.SystemsPrimitive
public import BCHM.Session3.ValRegular
import BCHM.Session1.SystemsIndexGraph
import BCHM.Session1.SystemsOrders
import BCHM.Session1.Linear
import BCHM.Session1.JetLength
import BCHM.Session1.RealDegree
import BCHM.Session1.BoundedGraphChange
import BCHM.Session1.BoundedLoss
import BCHM.Session2.ResolutionPencilGraph
import BCHM.Session2.ResolutionProduct
import BCHM.Resolution
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
/-! Comparing a birational series and a very ample system of polynomial
expressions in its coordinates on a common regular graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Index
open Session1 GraphChange
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X W T Z : Variety k} {π : X.S ⟶ Z.S}
    {n m c r : ℕ} {D : Divisor X} {H : Divisor W} {J P : Divisor T}
    {s : Fin n → X.F} {t : Fin m → W.F}

theorem regular_graph [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hz : IsIso Z.toSpec) (hπ : ProjectiveOver π) (hW : IsHProjective W.toSpec)
    (e : X.F ≃ₐ[k] W.F) :
    ∃ (T : Variety k) (a : Modification T X) (b : Modification T W),
      Graphs.Regular T ∧ ∀ t, a.pull t = b.pull (e t) := by
  let g := W.toSpec ≫ inv Z.toSpec
  have hg : ProjectiveOver g :=
    ⟨IsProjectiveMorphism.of_iso (Iso.refl _) (asIso Z.toSpec).symm (by simp [g]) hW,by simp [g]⟩
  have he : W.S.fromSpecStalk (genericPoint W.S) ≫ g =
      Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
        X.S.fromSpecStalk (genericPoint X.S) ≫ π := by
    apply (cancel_mono Z.toSpec).mp
    rw [Category.assoc,hg.2,Category.assoc,Category.assoc,hπ.2,generic_map,generic_map,
      ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => (e.commutes x).symm))
  obtain ⟨W',b,a,hn,_,h⟩ := Comparison.PencilGraph.common g π hg hπ e.toRingEquiv he
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨T,u,_,ht,_⟩ := initialResolution
    (RingHom.Finite.of_surjective _ (surjective_frobenius k p)) hn
  refine ⟨T,Resolution.compose a u,Resolution.compose b u,ht,fun z => ?_⟩
  rw [← a.pull_comp u _ rfl,← b.pull_comp u _ rfl]
  exact congrArg u.pull (h z).symm

theorem transformed_sections (e : X.F ≃ₐ[k] W.F) (hx : IsNormal X.S)
    (hs : Set.range s ⊆ complete D 1)
    (ht : ∀ j, t j ∈ (Submodule.span k (Set.range (e ∘ s)))^c) :
    ∀ j, ∃ x ∈ complete (c • D) 1, e x = t j := by
  intro j
  have h := ht j
  rw [Set.range_comp,← span_power_map,Submodule.span_pow] at h
  obtain ⟨x,hx',he⟩ := h
  exact ⟨x,section_span_mem hx _ x (Submodule.span_mono (Loss.sections_pow hs _) hx'),he⟩

theorem dominates (hw : IsNormal W.S) (hx : IsNormal X.S) (ht : IsNormal T.S)
    {a : Modification T X} {b : Modification T W}
    (hD : RCartier D) (hP : PullsTo a D P)
    (hH : Embedding H t) (hJ : PullsTo b H J)
    (he : ∀ j, ∃ x ∈ complete D 1, a.pull x = b.pull (t j)) :
    J ≤ P := by
  intro Q
  obtain ⟨j,ht',V,hV,hg⟩ := hH.2.2.1 (b.f Q.val)
  obtain ⟨x,hx',he⟩ := he j
  have hx₀ : x ≠ 0 := (map_ne_zero a.pull).mp (by rw [he]; exact (map_ne_zero _).mpr ht')
  obtain ⟨M,hM,_⟩ := principalExists x hx₀
  have hd : 0 ≤ D+M := by
    intro R
    have h := (unroundedSectionTest D ⊤ 1 x hx₀).mp hx' R trivial
    simpa [hM.2,add_comm] using h
  have hc := realAdd hD (realCartier (D := M)
    (fun _ => ⟨⊤,x,trivial,hx₀, fun R _ => hM.2 R⟩))
  have hz := coeffNonneg hx ht hc hd (coeffAdd (hP Q) (coeffPrincipal hM))
  have hE : EquationOn H V (t j)⁻¹ := by
    refine ⟨inv_ne_zero ht',fun R hR => ?_⟩
    have h := hg R hR
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    simpa [ord,eq_neg_iff_add_eq_zero,add_comm] using h
  have hj := hE.pullCoeff b Q hV
  rw [he] at hz
  rw [map_inv₀,ord,Scheme.ord_inv,Int.cast_neg] at hj
  rw [(hJ Q).unique hj hw]
  exact neg_le_iff_add_nonneg.mpr hz

theorem rank_fano [IsAlgClosed k] {I : Set ℚ} {K B : Divisor X} {ε : ℝ}
    (hd : topologicalKrullDim X.S = n)
    (h : RankOneCompletion π K B I)
    (he : ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T)
        (d : ℝ), LogDiscrepancy a K 0 E d → ε ≤ d) : Fano K n ε := by
  obtain ⟨hz,hπ,_,hq,ha,hk,_⟩ := h
  have hx := hk.1.1
  have hc := hk.1.2.1
  have hK := hq K (integralCanonical hc)
  have hX : IsHProjective X.toSpec := by
    have : IsProper π := isProper_of_isProjectiveMorphism _ hπ.1.1
    exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr
      ⟨X.quasiProjective,by rw [← hπ.1.2];infer_instance⟩
  refine ⟨hx,hX,hd,hc,hK,⟨Z,π,hz,hπ.1,ha⟩,fun W hw a => ?_⟩
  obtain ⟨S,⟨hs,hpush⟩,_⟩ := canonicalLift a hx hw _ hc
  obtain ⟨P,hP,_⟩ := pullbackExists hx hw a _ (qCartierReal hK)
  refine ⟨S,hs,hpush,fun E => ⟨P E,hP E,he W hw a E _ ⟨S,hs,hpush,?_⟩⟩⟩
  rw [add_zero,sub_sub_cancel]
  exact hP E

structure Model (K : Divisor X) (C : ℕ) where
  W : Variety k
  e : X.F ≃ₐ[k] W.F
  regular : Graphs.Regular W
  projective : IsHProjective W.toSpec
  m : ℕ
  H : Divisor W
  t : Fin m → W.F
  degree : EmbeddedDegree H t C
  r : ℕ
  positive : 0 < r
  bounded : r ≤ C
  lift : ∀ i, ∃ x ∈ complete (r • (-K)) 1, e x = t i

theorem Model.graph [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) {K : Divisor X}
    (R : Model K c) (hx : IsNormal X.S) (hq : QFactorial X) (hk : IsCanonical K)
    (hz : IsIso Z.toSpec) (hπ : ProjectiveOver π) :
    ∃ (T : Variety k) (a : Modification T X) (b : Modification T R.W) (J P : Divisor T),
      Graphs.Regular T ∧ PullsTo b R.H J ∧ Cartier J ∧
      QCartier (R.r • (-K)) ∧ PullsTo a (R.r • (-K)) P ∧ J ≤ P := by
  obtain ⟨T,a,b,ht,he⟩ := regular_graph hp hz hπ R.projective R.e
  have hm : QCartier (R.r • (-K)) := hq _ (fun P => by
    obtain ⟨z,hz⟩ := integralNegative (integralCanonical hk) P
    exact ⟨R.r*z,by simp only [Finsupp.smul_apply,nsmul_eq_mul,hz,Int.cast_mul,Int.cast_natCast]⟩)
  obtain ⟨P,hP,_⟩ := pullbackExists hx ht.normal a _ (qCartierReal hm)
  obtain ⟨J,hJ,_⟩ := pullbackExists R.regular.normal ht.normal b R.H (realCartier R.degree.1.1)
  have hI : IntegralDiv R.H := fun E => coeff_integer R.degree.1.1 E
  refine ⟨T,a,b,J,P,ht,hJ,ht.integralCartier _ (integral_pull R.regular hJ hI),hm,hP,
    dominates R.regular.normal hx ht.normal (qCartierReal hm) hP R.degree.1 hJ ?_⟩
  intro i
  obtain ⟨x,hx',hx''⟩ := R.lift i
  exact ⟨x,hx',by rw [he,hx'']⟩
end BCHM.Bounded.Index
end
