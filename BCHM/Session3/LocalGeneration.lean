module

public import BCHM.Session3.LocalFlips
public import BCHM.Types.Comparison
import BCHM.Session5.Residues
import BCHM.Session4.DirAmple
import BCHM.Session5.AmpleSums
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.FieldSimp

universe u

/-! Transfer the entire section algebra from a small ample model to
the original divisor and across an open immersion. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow Polynomial
open scoped Classical
namespace BCHM.Session3.Glue
open Graphs
variable {k : Type u} [Field k] {X Y W T : Variety k}

def AtOpen (π : X.S ⟶ W.S) (D : Divisor X) (V : W.S.Opens) [Nonempty (π ⁻¹ᵁ V)] :=
  ∃ G : Set (Polynomial X.F), G.Finite ∧ G ⊆ SectionAlgebra π D V ∧
    SectionAlgebra π D V = (Subring.closure
      (Set.range (fun s : Γ(W.S,V) => C (Residues.scalar π V s)) ∪ G) : Set (Polynomial X.F))

private theorem transfer (π : X.S ⟶ W.S) (ρ : Y.S ⟶ T.S) {D : Divisor X} {G : Divisor Y}
    {V : W.S.Opens} {U : T.S.Opens} [Nonempty (π ⁻¹ᵁ V)] [Nonempty (ρ ⁻¹ᵁ U)]
    (e : X.F ≃+* Y.F) (j : Γ(W.S,V) → Γ(T.S,U)) (hj : Function.Surjective j)
    (hs : ∀ s, e (Residues.scalar π V s) = Residues.scalar ρ U (j s))
    (he : ∀ n t, IsSection D (π ⁻¹ᵁ V) n t ↔ IsSection G (ρ ⁻¹ᵁ U) n (e t))
    (h : AtOpen ρ G U) : AtOpen π D V := by
  let E := Polynomial.mapEquiv e
  have heq : E '' SectionAlgebra π D V = SectionAlgebra ρ G U := by
    ext q
    obtain ⟨p,rfl⟩ := E.surjective q
    simp only [Set.mem_image,E.injective.eq_iff,exists_eq_right]
    change (∀ n, IsSection D (π ⁻¹ᵁ V) n (p.coeff n)) ↔
      ∀ n, IsSection G (ρ ⁻¹ᵁ U) n ((Polynomial.map e.toRingHom p).coeff n)
    simp only [Polynomial.coeff_map]
    exact forall_congr' fun n => he n _
  obtain ⟨S,hS,hsub,hspan⟩ := h
  have hi : E.symm '' SectionAlgebra ρ G U = SectionAlgebra π D V := by
    rw [← heq,Set.image_image]; simp
  let B := Set.range fun s : Γ(T.S,U) => C (Residues.scalar ρ U s)
  let A := Set.range fun s : Γ(W.S,V) => C (Residues.scalar π V s)
  have hb : E.symm '' B = A := by
    have eq (s : Γ(W.S,V)) : E.symm (C (Residues.scalar ρ U (j s))) =
        C (Residues.scalar π V s) := by
      apply E.symm_apply_eq.mpr
      change _ = Polynomial.map e.toRingHom (C _)
      rw [Polynomial.map_C]
      exact congrArg C (hs s).symm
    ext p
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      obtain ⟨s,rfl⟩ := hj u
      exact ⟨s,(eq s).symm⟩
    · rintro ⟨s,rfl⟩
      exact ⟨_,⟨j s,rfl⟩,eq s⟩
  refine ⟨E.symm '' S,hS.image _,(Set.image_mono hsub).trans hi.le,?_⟩
  change SectionAlgebra ρ G U = (Subring.closure (B ∪ S) : Set (Polynomial Y.F)) at hspan
  change SectionAlgebra π D V = (Subring.closure (A ∪ E.symm '' S) : Set (Polynomial X.F))
  rw [← hi,hspan,← hb,← Set.image_union]
  exact congrArg (fun R : Subring (Polynomial X.F) => (R : Set (Polynomial X.F)))
    (RingHom.map_closure E.symm.toRingHom (B ∪ S))

theorem full_generation [IsAlgClosed k] (hx : IsNormal X.S) {D : Divisor X}
    (hd : IntegralDiv D) (h : Model D) :
    FinitelyGeneratedOver (X := X) (U := X) (𝟙 X.S) D := by
  obtain ⟨T,a,G,ht,_,ha,hg,h⟩ := h
  have hrat : RationalDiv G := by
    intro E
    let P : Prime X := ⟨_,ha E⟩
    obtain ⟨i,hi⟩ := hd P
    exact ⟨i,by rw [hg P E rfl,hi]; simp⟩
  obtain ⟨m,hm,hA⟩ := Session5.ampleMultiple hrat h
  obtain ⟨n,hn,hgen⟩ := Directed.ample_multiple ht _ hA
  have hfg := semiampleAlgebra a.projective ht G
    ⟨n*m,mul_pos hn hm,by rw [mul_smul]; exact hgen⟩
  let φ : BirationalContraction (X := X) (U := X) (𝟙 X.S) :=
    ⟨T,ht,a.f,a.projective,T,ht,a,Modification.identity T,by simp [Modification.identity],
      fun E _ => ha E⟩
  refine Residues.transport φ G ?_ hfg
  intro V
  let e := Polynomial.mapEquiv a.pull
  change e '' SectionAlgebra (X := X) (U := X) (𝟙 X.S) D V = SectionAlgebra a.f G V
  ext q
  obtain ⟨p,rfl⟩ := e.surjective q
  simp only [Set.mem_image,e.injective.eq_iff,exists_eq_right]
  change (∀ n, IsSection D V n (p.coeff n)) ↔
    ∀ n, IsSection G (a.f ⁻¹ᵁ V) n ((Polynomial.map a.pull.toRingHom p).coeff n)
  simp only [Polynomial.coeff_map]
  exact forall_congr' fun n => by simpa using smallSections a hx ht ha hg V 1 n (p.coeff n)

theorem open_generation (i : T.S ⟶ W.S) [IsOpenImmersion i] (D : Divisor W) (V : W.S.Opens)
    [Nonempty V] [Nonempty (𝟙 W.S ⁻¹ᵁ V)] (hV : IsAffineOpen V) (hi : V ≤ i.opensRange)
    (h : FinitelyGeneratedOver (X := T) (U := T) (𝟙 T.S) (Open.divisor i D)) :
    AtOpen (X := W) (W := W) (𝟙 W.S) D V := by
  let U := i ⁻¹ᵁ V
  have : IsIso (i.app V) := i.isIso_app V hi
  have hu : IsAffineOpen U := hV.preimage_of_isOpenImmersion i hi
  have : IsDominant i := Open.dominant i
  have : Nonempty U := by
    obtain ⟨x,hx⟩ := Classical.arbitrary V
    obtain ⟨t,ht⟩ := hi hx
    exact ⟨⟨t,show i t ∈ V from ht.symm ▸ hx⟩⟩
  have : Nonempty (𝟙 T.S ⁻¹ᵁ U) := inferInstanceAs (Nonempty U)
  let e : W.F ≃+* T.F := RingEquiv.ofBijective _ (Open.open_bijective i)
  refine transfer (X := W) (W := W) (Y := T) (T := T) (𝟙 W.S) (𝟙 T.S) (U := U) e
    (i.app V) (asIso (i.app V)).commRingCatIsoToRingEquiv.surjective ?_ ?_ (h ⟨U,hu⟩)
  · intro s
    obtain ⟨t,ht⟩ := Classical.arbitrary U
    change dominantFunctionFieldMap i (W.S.germToFunctionField V s) =
      T.S.germToFunctionField U (i.app V s)
    rw [← W.S.algebraMap_germ_eq_germToFunctionField (show i t ∈ V from ht),
      dominant_stalk,i.germ_stalkMap_apply,T.S.algebraMap_germ_eq_germToFunctionField ht]
  intro n t
  change IsSection D V n t ↔ IsSection (Open.divisor i D) U n (dominantFunctionFieldMap i t)
  by_cases ht : t = 0
  · simp [ht,IsSection]
  rw [unroundedSectionTest _ _ _ _ ht,unroundedSectionTest _ _ _ _ ((_root_.map_ne_zero (dominantFunctionFieldMap i)).mpr ht)]
  constructor
  · intro h Q hQ
    rw [Open.coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact h (Open.prime i Q) hQ
  · intro h P hP
    obtain ⟨Q,rfl⟩ := Open.prime_of_image i P (hi hP)
    have h' := h Q hP
    rw [Open.coeff,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion] at h'
    exact h'

theorem small_generation (a : Modification X W) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hs : Small a) {D : Divisor W} {G : Divisor X} (hg : PushesTo a G D)
    (V : W.S.Opens) [Nonempty V] [Nonempty (𝟙 W.S ⁻¹ᵁ V)] [Nonempty (a.f ⁻¹ᵁ V)]
    (h : AtOpen (X := W) (W := W) (𝟙 W.S) D V) : AtOpen a.f G V := by
  refine transfer (X := X) (W := W) (Y := W) (T := W) a.f (𝟙 W.S) (U := V)
    a.pull.symm id Function.surjective_id ?_ ?_ h
  · intro s
    apply a.pull.symm_apply_eq.mpr
    obtain ⟨x,hx⟩ := Classical.arbitrary (a.f ⁻¹ᵁ V)
    change X.S.germToFunctionField (a.f ⁻¹ᵁ V) (a.f.app V s) = a.pull (W.S.germToFunctionField V s)
    rw [← W.S.algebraMap_germ_eq_germToFunctionField (show a.f x ∈ V from hx),
      ← a.pull_stalk,a.f.germ_stalkMap_apply]
    exact (X.S.algebraMap_germ_eq_germToFunctionField hx (f := a.f.app V s)).symm
  intro n t
  simpa using (smallSections a hw hx hs hg V 1 n (a.pull.symm t)).symm

end BCHM.Session3.Glue
end

/-! Finite generation on the open complement of the failure locus for
a divisor proportional to the adjoint modulo a twist from the target. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session3.Glue
open Graphs
variable {k : Type u} [Field k] {X Y W T : Variety k}

theorem rescale (hx : IsNormal X.S) {D F : Divisor X} (hd : IntegralDiv D)
    (h : Model D) {c : ℝ} (hc : 0 < c) (ht : QCartier (D-c • F)) : Model F := by
  obtain ⟨m,hm,hL⟩ := ht
  have hd' : IntegralDiv (m • D) := by
    intro P
    obtain ⟨i,hi⟩ := hd P
    exact ⟨m*i,by rw [Finsupp.nsmul_apply,nsmul_eq_mul,hi]; push_cast; rfl⟩
  have h' := scaleModel h (Nat.cast_pos.mpr hm : 0 < (m : ℝ))
  rw [Nat.cast_smul_eq_nsmul] at h'
  have he := shift hx hd' hL h'
  rw [smul_sub,sub_sub_cancel] at he
  have ht' := scaleModel (invertScale hm he) (inv_pos.mpr hc)
  rwa [inv_smul_smul₀ hc.ne'] at ht'

theorem restrict_qc (i : T.S ⟶ W.S) [IsOpenImmersion i] {D : Divisor W} (h : QCartier D) :
    QCartier (Open.divisor i D) := by
  obtain ⟨m,hm,hc⟩ := h
  refine ⟨m,hm,?_⟩
  rw [show m • Open.divisor i D = Open.divisor i (m • D) by ext; rfl]
  exact Open.cartier i hc

theorem local_generation [IsAlgClosed k] (a : Modification X W) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (K B : Divisor X) {m : ℕ} (hm : 0 < m) {D : Divisor W}
    (hd : IntegralDiv D) (hp : PushesTo a (m • (K+B)) D)
    (b : Modification Y T) (hy : IsNormal Y.S) (hs : Small b)
    (j : T.S ⟶ W.S) [IsOpenImmersion j] (hj : j ≫ W.toSpec = T.toSpec)
    {S : Divisor Y} {F : Divisor T} (hf : IntegralDiv F) (hF : PushesTo b S F)
    {c : ℝ} (hc : 0 < c) (hprop : QCartier (Open.divisor j D - c • F))
    (O : Set T.S) (ho : ∀ y ∈ O, ¬ FailsAt a K B (j y)) :
    Comparison.LocalFG b.f S O := by
  intro V hne hsub
  obtain ⟨y,hy'⟩ := Classical.arbitrary (b.f ⁻¹ᵁ V.val)
  have hv : (V.val : Set T.S).Nonempty := ⟨b.f y,hy'⟩
  have : Nonempty V.val := ⟨⟨b.f y,hy'⟩⟩
  have : Nonempty (𝟙 T.S ⁻¹ᵁ V.val) := inferInstanceAs (Nonempty V.val)
  let R := Open.openPart T V.val hv
  let i : R.S ⟶ T.S := V.val.ι
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion V.val.ι)
  have hi : (i ≫ j) ≫ W.toSpec = R.toSpec := by rw [Category.assoc,hj]
  have hl := local_of_flips a hx hw hm hp (i ≫ j) hi (fun z => ho (i z) (hsub z.property))
  have hR := normal (i ≫ j) hw
  have hd' : IntegralDiv (Open.divisor (i ≫ j) D) := fun P => hd (Open.prime (i ≫ j) P)
  have hg := global_model hR hd' hl
  have hprop' : QCartier (Open.divisor (i ≫ j) D - c • Open.divisor i F) := by
    rw [show Open.divisor (i ≫ j) D - c • Open.divisor i F =
      Open.divisor i (Open.divisor j D - c • F) by ext; rfl]
    exact restrict_qc i hprop
  have hm' := rescale hR hd' hg hc hprop'
  have hfg := full_generation hR (fun P => hf (Open.prime i P)) hm'
  have hle : V.val ≤ i.opensRange := fun t ht => ⟨⟨t,ht⟩,rfl⟩
  exact small_generation b hy (normal j hw) hs hF _ (open_generation i F _ V.property hle hfg)

end BCHM.Session3.Glue
end
