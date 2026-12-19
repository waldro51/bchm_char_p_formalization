module

public import BCHM.Session4.GroundChange
public import BCHM.Session5.FieldTensor
public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.Ground
open Session1 BB.Line NV.ScalarExtension
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
  {X W : Variety k} {Y T : Variety Ω} (C : Change X Y) (R : Change W T)
  (a : Modification W X) (b : Modification T Y)

theorem fieldSquare (h : R.f ≫ a.f = b.f ≫ C.f) (f : X.F) :
    R.i (a.pull f) = b.pull (C.i f) := by
  have he : CommRingCat.ofHom a.pull.toRingHom ≫ CommRingCat.ofHom R.i =
      CommRingCat.ofHom C.i ≫ CommRingCat.ofHom b.pull.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
    have hC : Y.S.fromSpecStalk (genericPoint Y.S) ≫ C.f = _ := C.generic
    have hR : T.S.fromSpecStalk (genericPoint T.S) ≫ R.f = _ := R.generic
    rw [Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc,← a.generic,
      ← hC,← Category.assoc,← Category.assoc,← hR,← b.generic,Category.assoc,Category.assoc,h]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) f

theorem uniformizer (hx : IsNormal X.S) (P : Prime X) : ∃ t : X.F, t ≠ 0 ∧ ord P t = 1 := by
  have := primeStalkDVR hx P
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  exact ⟨_,Scheme.algebraMap_functionField_ne_zero ht.ne_zero,Scheme.ord_algebraMap_irreducible ht⟩

theorem avoidsGeneric (hw : IsNormal W.S) (E : Prime W) : a.f E.val ≠ genericPoint X.S := by
  intro h
  obtain ⟨t,ht,ho⟩ := uniformizer hw E
  obtain ⟨s,rfl⟩ := a.pull.surjective t
  have hz := genericOrder (τ := a.pull.toRingHom) a.generic E h s (fun e => ht (by rw [e,map_zero]))
  exact one_ne_zero (ho.symm.trans hz)

/-- Matching canonical frames after base change. The two ramification
indices agree by evaluating the same parameter on the strict transform. -/
theorem push (h : R.f ≫ a.f = b.f ≫ C.f) {K : Divisor X} {L : Divisor W}
    (hk : PushesTo a L K) : PushesTo b (R.pull L) (C.pull K) := by
  intro Q F hF
  have he : a.f (R.f F.val) = C.f Q.val := by
    change (R.f ≫ a.f) F.val = _
    rw [h,Scheme.Hom.comp_apply,hF]
  rcases R.primeImage F with hf | hf
  · rw [R.divisors.generic L F hf,C.divisors.generic K Q
      (he.symm.trans ((congrArg a.f hf).trans (generic_image a.generic)))]
  let E : Prime W := ⟨_,hf⟩
  have hp := (C.primeImage Q).resolve_left (fun hz => avoidsGeneric a R.sourceNormal E (he.trans hz))
  let P : Prime X := ⟨_,hp⟩
  rw [R.divisors.prime L F E rfl,C.divisors.prime K Q P rfl,hk P E he]

/-- A real local equation transforms coefficient by coefficient even if
a prime over the larger field dominates the original variety. -/
theorem localFormula {D : Divisor X} {V : X.S.Opens} {r : ℕ} (c : Fin r → ℝ)
    (f : Fin r → X.F) (hf : ∀ i, f i ≠ 0)
    (hd : ∀ P : Prime X, P.val ∈ V → D P = ∑ i, c i * (ord P (f i) : ℝ))
    (Q : Prime Y) (hq : C.f Q.val ∈ V) :
    C.pull D Q = ∑ i, c i * (ord Q (C.i (f i)) : ℝ) := by
  rcases C.primeImage Q with h|h
  · rw [C.divisors.generic D Q h]
    exact (Finset.sum_eq_zero fun i _ => by rw [genericOrder C.generic Q h _ (hf i),
      Int.cast_zero,mul_zero]).symm
  let P : Prime X := ⟨_,h⟩
  rw [C.divisors.prime D Q P rfl,hd P hq]
  exact Finset.sum_congr rfl fun i _ => by
    rw [primeOrder C.sourceNormal C.normal C.generic C.unramified Q h _ (hf i)]
    rfl

theorem pullback (h : R.f ≫ a.f = b.f ≫ C.f) {D : Divisor X} {G : Divisor W}
    (hd : RCartier D) (hg : PullsTo a D G) : PullsTo b (C.pull D) (R.pull G) := by
  intro F
  obtain ⟨V,r,c,f,hv,hf,he⟩ := hd.localData (a.f (R.f F.val))
  have hp : C.f (b.f F.val) ∈ V := by
    change (b.f ≫ C.f) F.val ∈ V
    rw [← h]
    exact hv
  have he' (P : Prime W) (hP : P.val ∈ a.f ⁻¹ᵁ V) :
      G P = ∑ i, c i * (ord P (a.pull (f i)) : ℝ) :=
    (hg P).unique ⟨V,r,c,f,hP,hf,he,rfl⟩ C.sourceNormal
  refine ⟨C.f ⁻¹ᵁ V,r,c,fun i => C.i (f i),hp,fun i => (map_ne_zero _).mpr (hf i),
    localFormula C c f hf he,?_⟩
  rw [localFormula R c (fun i => a.pull (f i)) (fun i => (map_ne_zero _).mpr (hf i))
    he' F hv]
  exact Finset.sum_congr rfl fun i _ => by rw [fieldSquare C R a b h]

end BCHM.Session4.Ground
end
end
