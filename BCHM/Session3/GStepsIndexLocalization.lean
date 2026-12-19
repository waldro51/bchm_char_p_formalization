module

public import BCHM.Types.Graphs
public import BCHM.Session3.ParameterForms
import BCHM.Session1.Linear
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjective
import Mathlib.Tactic.Linarith

/-! Restriction of polarizations to the ordinary generic fibre.
We work over the actual function field of the centre. Stalk and
order transport uses the flat preimmersion into the total space. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.HProjective Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Index
variable {k l : Type u} [Field k] [Field l] {X T C : Variety k} {Z : Variety l}
    (i : Z.S ⟶ T.S) [IsDominant i] [IsPreimmersion i]

private def horizontal : Prime Z ↪ Prime T :=
  ⟨fun P => ⟨i P.val,(coheight_eq_of_isDominant_of_isPreimmersion i P.val).trans P.property⟩,
    fun _ _ h => Subtype.ext (i.isEmbedding.injective (congrArg Subtype.val h))⟩

private def loc (D : Divisor T) : Divisor Z :=
  D.comapDomain (horizontal i) (horizontal i).injective.injOn

@[simp] private theorem loc_coeff (D : Divisor T) (P : Prime Z) :
    loc i D P = D (horizontal i P) := rfl

private theorem loc_ord (P : Prime Z) (f : T.F) :
    ord P (dominantFunctionFieldMap i f) = ord (horizontal i P) f :=
  ord_dominantFunctionFieldMap_of_isPreimmersion i f P.val

private theorem loc_cartier {D : Divisor T} (hd : Cartier D) : Cartier (loc i D) := by
  intro z
  obtain ⟨V,f,hv,hf,h⟩ := hd (i z)
  refine ⟨i ⁻¹ᵁ V,dominantFunctionFieldMap i f,hv,(map_ne_zero _).mpr hf,fun P hp => ?_⟩
  rw [loc_coeff,loc_ord,h (horizontal i P) hp]

private theorem loc_section {D : Divisor T} {m : ℕ} {f : T.F} {V : T.S.Opens}
    (hv : ∀ z : Z.S, i z ∈ V) (hs : IsSection D V m f) :
    IsSection (loc i D) ⊤ m (dominantFunctionFieldMap i f) := by
  rcases hs with rfl|hs
  · exact Or.inl (map_zero _)
  right
  intro P _
  rw [loc_coeff,loc_ord]
  exact hs _ (hv P.val)

private theorem loc_generates [Flat i] {D : Divisor T} {m : ℕ} {f : T.F} (z : Z.S) :
    GeneratesAt (loc i D) m (dominantFunctionFieldMap i f) z ↔ GeneratesAt D m f (i z) := by
  constructor
  · rintro ⟨hf,V,hv,h⟩
    have hn := (map_ne_zero_iff _ (dominantFunctionFieldMap i).injective).mp hf
    obtain ⟨A,ha,-,he⟩ := equation_of_generization (-(m • D)) (i z) hn (by
      intro P hP
      obtain ⟨w,hw,he⟩ := Flat.generalizingMap i hP
      let Q : Prime Z := ⟨w,by
        rw [← coheight_eq_of_isDominant_of_isPreimmersion i w,he]; exact P.property⟩
      have hQ : horizontal i Q = P := Subtype.ext he
      have h' := h Q (hw.mem_open V.isOpen hv)
      rw [loc_coeff,loc_ord,hQ] at h'
      rw [Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul]
      linarith)
    refine ⟨hn,A,ha,fun P hp => ?_⟩
    have h' := he P hp
    rw [Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul] at h'
    linarith
  · rintro ⟨hf,V,hv,h⟩
    refine ⟨(map_ne_zero _).mpr hf,i ⁻¹ᵁ V,hv,fun P hP => ?_⟩
    rw [loc_coeff,loc_ord]
    exact h (horizontal i P) hP

def point (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

private theorem loc_ample [Flat i] [IsAffineHom i] {g : T.S ⟶ X.S} {x : X.S}
    (hp : IsHProjective Z.toSpec) (hconst : ∀ z : Z.S, g (i z) = x) {D : Divisor T}
    (ha : AmpleCartier g D) (hg : ∀ y : T.S, ∃ f, IsSection D ⊤ 1 f ∧ GeneratesAt D 1 f y) :
    GeneratedAmple (loc i D) := by
  have hc := loc_cartier i ha.1
  refine ⟨hc,⟨point l,Z.toSpec,inferInstanceAs (IsIso (𝟙 (Spec (.of l)))),
    ⟨hp,Category.comp_id _⟩,Session1.ampleOfCartier ⟨hc,?_⟩⟩,?_⟩
  · intro V z hz
    obtain ⟨A,hA,hx,-⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    have hx' (y : Z.S) : g (i y) ∈ A := (hconst y).symm ▸ hx
    obtain ⟨m,f,W,hm,hf,hzW,hW,he⟩ := ha.2 ⟨A,hA⟩ (i z) (hx' z)
    have : Subsingleton (point l).S := inferInstanceAs (Subsingleton (PrimeSpectrum l))
    let u : Z.S ⟶ (point l).S := Z.toSpec
    have hv (y : Z.S) : u y ∈ V.val := by rwa [Subsingleton.elim (u y) (u z)]
    refine ⟨m,dominantFunctionFieldMap i f,i ⁻¹ᵁ W,hm,?_,hzW,hW.preimage i,fun y => ?_⟩
    · exact (loc_section i (V := g ⁻¹ᵁ A) hx' hf).imp_right fun h P _ => h P trivial
    change i y ∈ W ↔ u y ∈ V.val ∧ _
    rw [he,loc_generates]
    exact ⟨fun h => ⟨hv y,h.2⟩,fun h => ⟨hx' y,h.2⟩⟩
  · intro z
    obtain ⟨f,hf,hg⟩ := hg (i z)
    exact ⟨_,loc_section i (fun _ => trivial) hf,(loc_generates i z).mpr hg⟩

/-- Localize a polarized adjunction equation at the generic point of
the actual centre, keeping its residue field without an algebraic extension. -/
theorem on_normalization {Z : Variety C.F} {π : T.S ⟶ C.S} (i : Z.S ⟶ T.S)
    (hp : IsHProjective Z.toSpec) (hgen : i (genericPoint Z.S) = genericPoint T.S)
    (hsq : IsPullback i Z.toSpec π (C.S.fromSpecStalk (genericPoint C.S)))
    {g : T.S ⟶ X.S} {j : C.S ⟶ X.S} (hs : π ≫ j = g)
    {x : X.S} (hx : j (genericPoint C.S) = x)
    {s : ℕ} {L Θ M : Divisor T} {t : ℚ}
    (hdual : ∃ L' : Divisor Z, DualityTest s L' ∧
      ∀ (P : Prime Z) (Q : Prime T), i P.val = Q.val → L' P = L Q)
    (ha : AmpleCartier g M) (hg : ∀ y : T.S, ∃ f, IsSection M ⊤ 1 f ∧ GeneratesAt M 1 f y)
    (he : 0 ≤ Θ) (hrel : ∃ (m : ℕ) (f : T.F), 0 < m ∧ f ≠ 0 ∧
      ∀ Q : Prime T, g Q.val = x → (m • (L+Θ+(t:ℝ) • M)) Q = (ord Q f : ℝ)) :
    ∃ L' M' Θ' : Divisor Z, DualityTest s L' ∧ GeneratedAmple M' ∧ 0 ≤ Θ' ∧
      ∃ m : ℕ, 0 < m ∧ LinEq (m • (L'+Θ'+(t:ℝ) • M')) 0 := by
  have : IsDominant i := ((tfae_isDominant_of_isIntegral i).out 1 2).mpr hgen
  have : Flat i := MorphismProperty.of_isPullback hsq.flip (flat_fromSpecStalk _ _)
  have : IsPreimmersion i := MorphismProperty.of_isPullback hsq.flip inferInstance
  have := C.quasiProjective.isSeparated
  have : IsAffineHom (C.S.fromSpecStalk (genericPoint C.S)) := IsAffineHom.of_comp _ C.toSpec
  have : IsAffineHom i := MorphismProperty.of_isPullback hsq.flip inferInstance
  have hconst (z : Z.S) : g (i z) = x := by
    rw [← hs,Scheme.Hom.comp_apply]
    refine (congrArg j ?_).trans hx
    rw [← Scheme.Hom.comp_apply,hsq.w,Scheme.Hom.comp_apply]
    exact (congrArg (C.S.fromSpecStalk (genericPoint C.S))
      (Subsingleton.elim (α := PrimeSpectrum C.S.functionField)
        _ (IsLocalRing.closedPoint C.S.functionField))).trans Scheme.fromSpecStalk_closedPoint
  obtain ⟨L',hL',hL⟩ := hdual
  obtain ⟨m,f,hm,hf,hu⟩ := hrel
  refine ⟨L',loc i M,loc i Θ,hL',loc_ample i hp hconst ha hg,
    fun P => he (horizontal i P),m,hm,dominantFunctionFieldMap i f,(map_ne_zero _).mpr hf,?_⟩
  intro P
  rw [sub_zero,loc_ord,← hu (horizontal i P) (hconst P.val)]
  simp only [Finsupp.smul_apply,Finsupp.add_apply,loc_coeff,hL P (horizontal i P) rfl]

end BCHM.Graphs.Index
end
