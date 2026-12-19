module

public import BCHM.Session4.FibrePoint
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Finite diagrams of affine opens with marked functions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.Fibre
variable {k : Type u} [Field k] {S B T : Scheme.{u}}

theorem testSet (k : Type u) [Field k] (R : CommRingCat.{u}) [Algebra k R]
    [Algebra.FiniteType k R] :
    ∃ G : Set R, G.Countable ∧ ∀ {A : CommRingCat.{u}} (f g : R ⟶ A),
      (∀ c, f (algebraMap k R c) = g (algebraMap k R c)) →
      (∀ z ∈ G, f z = g z) → f = g := by
  obtain ⟨G,hG⟩ := Algebra.FiniteType.out (R:=k) (A:=R)
  refine ⟨G,G.countable_toSet,?_⟩
  intro A f g hc h
  ext r
  have hr : r ∈ Algebra.adjoin k (G : Set R) := by rw [hG]; trivial
  induction hr using Algebra.adjoin_induction with
  | mem _ hx => exact h _ hx
  | algebraMap c => exact hc c
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]

/-- The same countable collection controls every scalar extension and
every choice of chart on its source. -/
theorem control (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    (π : S ⟶ B) [LocallyOfFiniteType π] {U : B.Opens} (hU : IsAffineOpen U)
    {V : S.Opens} (hV : IsAffineOpen V) (le : V ≤ π ⁻¹ᵁ U)
    (D : Set Γ(S,V)) (hD : D.Countable) :
    ∃ Z : Set Γ(B,U), Z.Countable ∧ ∀ {A : CommRingCat.{u}}
      (a g : Γ(B,U) ⟶ A), (∀ z ∈ Z, g z = a z) →
      ∀ r : Γ(S,V) ⟶ A, π.appLE U V le ≫ r = a →
      ∃ s : Γ(S,V) ⟶ A, π.appLE U V le ≫ s = g ∧ ∀ t ∈ D, s t = r t := by
  letI := algebra b U
  letI := algebra (π ≫ b) V
  have := finiteType b hU
  have := finiteType (π ≫ b) hV
  obtain ⟨G,hG,hgen⟩ := testSet k Γ(B,U)
  let d := π.appLE U V le
  obtain ⟨C,hC,h⟩ := fieldData k (D ∪ d '' G) (hD.union (hG.image d))
  refine ⟨G ∪ scalar b U '' C,hG.union (hC.image _),?_⟩
  intro A a g hag r hr
  have hc (c : k) : r (scalar (π ≫ b) V c) = a (scalar b U c) := by
    rw [← scalar_comp b π le,← hr]
    rfl
  obtain ⟨s,hs,ht⟩ := h r.hom (g.hom.comp (scalar b U).hom) (fun c h' =>
    (hag _ (.inr ⟨c,h',rfl⟩)).trans (hc c).symm)
  refine ⟨CommRingCat.ofHom s,hgen _ _ (fun c => ?_) (fun z hz => ?_),
    fun t h' => ht t (.inl h')⟩
  · change s ((scalar b U ≫ d) c) = g (scalar b U c)
    rw [show scalar b U ≫ d = scalar (π ≫ b) V from scalar_comp b π le]
    exact hs c
  · exact (ht (d z) (.inr ⟨z,hz,rfl⟩)).trans
      ((DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) z).trans (hag z (.inl hz)).symm)

variable {π : S ⟶ B} {U : B.Opens} {A V : S.Opens} {p : T ⟶ S}

/-- A test for equality after restricting a twisted chart map. -/
theorem chartTest (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b] [LocallyOfFiniteType π]
    (hA : IsAffineOpen A) (le : A ≤ π ⁻¹ᵁ U) :
    ∃ G : Set Γ(S,A), G.Countable ∧ ∀ {R : CommRingCat.{u}} (f g : Γ(S,A) ⟶ R),
      π.appLE U A le ≫ f = π.appLE U A le ≫ g → (∀ t ∈ G, f t = g t) → f = g := by
  letI := algebra (π ≫ b) A
  have := finiteType (π ≫ b) hA
  obtain ⟨G,hG,h⟩ := testSet k Γ(S,A)
  refine ⟨G,hG,?_⟩
  intro R f g he
  apply h
  intro c
  have e := congrArg (scalar b U ≫ ·) he
  rw [← Category.assoc,← Category.assoc,scalar_comp] at e
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) c

variable {F : Type u} [Field F]
def send (q : T ⟶ Spec (.of F)) (a : Γ(B,U) ⟶ CommRingCat.of F)
    (O : T.Opens) : Γ(B,U) ⟶ Γ(T,O) := a ≫ scalar q O

theorem send_res (q : T ⟶ Spec (.of F)) (a : Γ(B,U) ⟶ CommRingCat.of F)
    {O W : T.Opens} (h : W ≤ O) :
    send q a O ≫ T.presheaf.map (homOfLE h).op = send q a W := by
  rw [send,Category.assoc,scalar_res]; rfl

theorem send_spec (q : T ⟶ Spec (.of F)) (a : Γ(B,U) ⟶ CommRingCat.of F)
    (O : T.Opens) :
    O.toSpecΓ ≫ Spec.map (send q a O) = O.ι ≫ q ≫ Spec.map a := by
  rw [send,scalar,Spec.map_comp,Spec.map_comp,← Category.assoc,
    ← Category.assoc,Scheme.Opens.toSpecΓ_SpecMap_appLE]
  simp

theorem section_ext {R : CommRingCat.{u}} {O : T.Opens} (u v : R ⟶ Γ(T,O))
    (he : O.toSpecΓ ≫ Spec.map u = O.toSpecΓ ≫ Spec.map v) : u = v := by
  have h := congrArg Scheme.Hom.appTop he
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,Scheme.Opens.toSpecΓ_appTop,
    ← Category.assoc,← Category.assoc,Scheme.ΓSpecIso_naturality,Scheme.ΓSpecIso_naturality] at h
  exact (cancel_mono O.topIso.inv).mp ((cancel_epi (Scheme.ΓSpecIso R).hom).mp
    (by simpa only [Category.assoc] using h))

theorem section_comp (q : T ⟶ Spec (.of F)) (a : Γ(B,U) ⟶ CommRingCat.of F)
    (hU : IsAffineOpen U) (he : p ≫ π = q ≫ Spec.map a ≫ hU.fromSpec)
    (le : A ≤ π ⁻¹ᵁ U) :
    π.appLE U A le ≫ p.app A = send q a (p ⁻¹ᵁ A) := by
  apply section_ext
  apply (cancel_mono hU.fromSpec).mp
  rw [send_spec,Spec.map_comp,← Category.assoc]
  rw [Scheme.Opens.toSpecΓ_naturality]
  simp only [Category.assoc,Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc,
    IsAffineOpen.toSpecΓ_fromSpec,Category.comp_id]
  simp only [Scheme.Hom.resLE_comp_ι,morphismRestrict_ι_assoc,Category.assoc,he]

end BCHM.Session4.Fibre
end
