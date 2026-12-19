module

public import BCHM.Types.Bounded
public import BCHM.GenericFibreSteps
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import BCHM.Session1.Restriction
import BCHM.Session3.Weil
import Mathlib.Tactic.Linarith

/-! A series with zero positive pieces on a point, a trace with a pole,
and a necessary smoothness condition for dual localization over a point.
These identify the missing hypotheses in the original statements. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded
attribute [local instance] Variety.scalars

private theorem point_constants {k : Type u} [Field k] (X : Variety k) [IsIso X.toSpec] :
    Function.Surjective (algebraMap k X.F) := by
  have := IsAffine.of_isIso X.toSpec
  have := functionField_isFractionRing_of_isAffineOpen X.S ⊤ (isAffineOpen_top X.S)
  let f := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop
  have : IsIso X.toSpec.appTop := inferInstanceAs (IsIso (X.toSpec.app ⊤))
  have : IsIso f := by unfold f; infer_instance
  have hf := (ConcreteCategory.bijective_of_isIso f).surjective
  intro z
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective Γ(X.S,⊤) z
  obtain ⟨x,rfl⟩ := hf a
  obtain ⟨y,rfl⟩ := hf b
  exact ⟨x/y,map_div₀ (algebraMap k X.F) x y⟩

private theorem zeroSeriesOnPoint {k : Type u} [Field k] (X : Variety k) [IsIso X.toSpec] :
    ∃ (V : ℕ → Set X.F),
      IsIso X.toSpec ∧ Multiplicative V ∧ BirationalSeries X (V 1) ∧
      (∀ i, ∀ x ∈ V i, ∀ y ∈ V i, x+y ∈ V i ∧ ∀ a : k, a • x ∈ V i) ∧
      CanEmbed (complete (0 : Divisor X) 1) 0 ∧
      ¬ ∃ (B : ℕ) (J : Divisor X), 0 < B ∧ LinEq J 0 ∧ CanEmbed (V (B*1)) J := by
  have ha := IsAffine.of_isIso X.toSpec
  have hs := point_constants X
  let V : ℕ → Set X.F := fun i => {x | i = 0 ∨ x = 0}
  refine ⟨V,inferInstance,⟨Or.inl rfl,?_⟩,?_,?_,?_,?_⟩
  · rintro i j x (rfl|rfl) y (rfl|rfl) <;> simp [V]
  · apply top_unique
    intro z _
    obtain ⟨a,rfl⟩ := hs z
    exact (IntermediateField.adjoin k (ratios (V 1))).algebraMap_mem a
  · intro i x hx y hy
    by_cases h : i = 0
    · simp [V,h]
    · have hx' : x = 0 := Or.resolve_left hx h
      have hy' : y = 0 := Or.resolve_left hy h
      simp [V,hx',hy']
  · have hgen (x : X.S) : GeneratesAt 0 1 (1 : X.F) x :=
      ⟨one_ne_zero,⊤,trivial,by simp [ord]⟩
    have hsec : (1 : X.F) ∈ complete 0 1 := Or.inr (by simp [ord])
    refine ⟨1,fun _ => 1,⟨fun _ => ⟨⊤,1,trivial,one_ne_zero,by simp [ord]⟩,
      fun _ => ⟨one_ne_zero,hsec⟩,fun x => ⟨0,hgen x⟩,?_⟩,?_⟩
    · intro i
      refine ⟨⊤,inferInstance,isAffineOpen_top X.S,fun x => iff_of_true trivial (hgen x),?_⟩
      ext z
      obtain ⟨a,rfl⟩ := hs z
      exact iff_of_true ⟨((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop) a,rfl⟩
        (Subalgebra.algebraMap_mem _ a)
    · rintro _ ⟨i,rfl⟩
      exact hsec
  · rintro ⟨B,J,hB,_,n,s,h,hsub⟩
    obtain ⟨i,_⟩ := h.2.2.1 (genericPoint X.S)
    have he : B * 1 = 0 ∨ s i = 0 := hsub (Set.mem_range_self i)
    exact (h.2.1 i).1 (he.resolve_left (by simpa using hB.ne'))

theorem zeroPositiveSeries (k : Type u) [Field k] :
    ∃ (X : Variety k) (V : ℕ → Set X.F),
      IsIso X.toSpec ∧ Multiplicative V ∧ BirationalSeries X (V 1) ∧
      (∀ i, ∀ x ∈ V i, ∀ y ∈ V i, x+y ∈ V i ∧ ∀ a : k, a • x ∈ V i) ∧
      CanEmbed (complete (0 : Divisor X) 1) 0 ∧
      ¬ ∃ (B : ℕ) (J : Divisor X), 0 < B ∧ LinEq J 0 ∧ CanEmbed (V (B*1)) J := by
  let X : Variety k :=
    { S := Spec (.of k)
      toSpec := 𝟙 _
      quasiProjective := IsHProjective.isHQuasiProjective
        ⟨0,(projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,
          projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩ }
  have hi : IsIso X.toSpec := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  exact ⟨X,zeroSeriesOnPoint X⟩

/-- On any normal variety with a prime, a half-integral divisor can hide
a pole from the paired local-equation test. At q = 1 the trace is just
multiplication by a rational function. -/
theorem traceWithPole {k : Type u} [Field k] {X : Variety k} (hx : IsNormal X.S) (P : Prime X) :
    ∃ (K : Divisor X) (T : X.F →+ X.F), PerfectTrace K 1 T ∧
      ¬ T '' complete (-K) (1*(0+1)-1) ⊆ complete (-K) 0 := by
  have := primeStalkDVR hx P
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let w := (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField a)⁻¹
  have hw : w ≠ 0 := inv_ne_zero (Scheme.algebraMap_functionField_ne_zero ha.ne_zero)
  have hP : ord P w = -1 := by
    simp [w,ord,Scheme.ord_inv,Scheme.ord_algebraMap_irreducible ha]
  let c := fun Q : Prime X => if ord Q w = 0 then (0 : ℝ) else 1/2
  have hfin : (Function.support c).Finite :=
    (finiteOrderSupport w).subset (fun Q h h0 => h (ite_eq_left h0))
  let K : Divisor X := Finsupp.ofSupportFinite c hfin
  let T : X.F →+ X.F := AddMonoidHom.mulLeft w
  refine ⟨K,T,⟨?_,?_⟩,?_⟩
  · intro z t
    change w * (z^1*t) = z * (w*t)
    rw [pow_one,mul_left_comm]
  · rintro x f ⟨V,hxV,_,he⟩
    have hzero (Q : Prime X) (hQ : Q.val ∈ V) : ord Q w = 0 := by
      by_contra hn
      have heq : c Q = (ord Q f : ℝ) := he Q hQ
      rw [show c Q = 1/2 by exact ite_eq_right hn] at heq
      have h1 : 0 < ord Q f := by exact_mod_cast (show (0 : ℝ) < (ord Q f : ℝ) by linarith)
      have h2 : ord Q f < 1 := by exact_mod_cast (show (ord Q f : ℝ) < 1 by linarith)
      omega
    obtain ⟨b,hb,hb'⟩ := Session1.germ_unit_of_order_zero hx hxV w hw hzero
    let R := X.S.presheaf.stalk x
    let i := algebraMap R X.S.functionField
    change (∀ t : R, w * (f^(1-1 : ℕ)*i t) ∈ Set.range i) ∧
      (∀ t : R, t ∉ Ideal.span {z : R | ∃ y ∈ IsLocalRing.maximalIdeal R, z = y^1} →
        ∃ u : R, w * (f^(1-1 : ℕ)*i (u*t)) = 1)
    change i b = w at hb'
    constructor
    · intro t
      exact ⟨b*t,by simp [map_mul,hb']⟩
    intro t ht
    have htu : IsUnit t := IsLocalRing.notMem_maximalIdeal.mp
      (fun h => ht (Ideal.subset_span ⟨t,h,(pow_one t).symm⟩))
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (hb.mul htu)
    refine ⟨u,?_⟩
    have hh := congrArg i hu
    rw [map_one,map_mul,map_mul,hb'] at hh
    simpa only [Nat.sub_self,pow_zero,one_mul,map_mul,mul_comm (i u),mul_assoc] using hh
  · intro h
    have hm : w ∈ complete (-K) 0 :=
      h ⟨1,Or.inr (by simp [ord]),show w * 1 = w by simp⟩
    have hle := hm.resolve_left hw P trivial
    simp [hP] at hle

/-- For a contraction to a point, any witness to the localization conclusion
forces smoothness of the source. Thus singular normal projective sources
are excluded, even with zero boundary. -/
theorem pointLocalizationSmooth {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed k]
    {X U : Variety k} {T : Variety Ω} {π : X.S ⟶ U.S} [IsIso U.toSpec]
    (hπ : Contraction π) {F : Generic.Normalized π T} (S : Generic.GenericStage F)
    {J : Divisor S.Y} (h : Generic.DualCanonical J) : Smooth X.toSpec := by
  have hsur := point_constants U
  have hb : Function.Bijective (algebraMap k U.F) := ⟨(algebraMap k U.F).injective,hsur⟩
  have : IsAlgClosed U.F := IsAlgClosed.of_ringEquiv k U.F
    (RingEquiv.ofBijective (algebraMap k U.F) hb)
  have : IsIso (CommRingCat.ofHom (algebraMap k U.F)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  have hev : U.S.fromSpecStalk (genericPoint U.S) ≫ U.toSpec =
      Spec.map (CommRingCat.ofHom (algebraMap k U.F)) := by
    rw [show U.toSpec = U.S.toSpecΓ ≫ Spec.map U.toSpec.appTop ≫
      Spec.map (Scheme.ΓSpecIso (.of k)).inv by
        rw [← Scheme.toSpecΓ_naturality_assoc]; simp]
    rw [← Category.assoc,Scheme.fromSpecStalk_toSpecΓ,← Spec.map_comp,← Spec.map_comp]
    rfl
  have ht : IsIso (U.S.fromSpecStalk (genericPoint U.S) ≫ U.toSpec) := by
    rw [hev]
    infer_instance
  have hi : IsIso (U.S.fromSpecStalk (genericPoint U.S)) :=
    IsIso.of_isIso_comp_right _ U.toSpec
  have : IsIso S.a.f := MorphismProperty.of_isPullback S.square.flip hi
  have hs := h.smooth S.normal S.projective
  rw [← hπ.1.2,← IsIso.inv_hom_id_assoc S.a.f π,S.square.w]
  infer_instance

end BCHM.Bounded
end
