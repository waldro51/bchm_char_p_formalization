module

public import BCHM.Types.NefReduction
public import BCHM.Session5.MovField

/-! Finite presentations of chains, with vertices on a resolving model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Links
open BCHM.NV
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
  {X W U : Variety k} {π : X.S ⟶ U.S} {G : ℕ → Polarized π}
attribute [local instance] Variety.scalars

def Link (G : ℕ → Polarized π) (x y : X.F →ₐ[k] Ω) : Prop :=
  ∃ (F : Incidence G) (a b : F.T.F →ₐ[k] Ω),
    a.comp F.pt = x ∧ b.comp F.pt = y ∧ a.comp F.param = b.comp F.param

private theorem directed {x y : X.F →ₐ[k] Ω} (h : Chain G x y) :
    Relation.ReflTransGen (Link G) x y ∧ Relation.ReflTransGen (Link G) y x := by
  induction h with
  | rel x y h =>
    obtain ⟨F,a,b,ha,hb,he,-⟩ := h
    exact ⟨.single ⟨F,a,b,ha,hb,he⟩,.single ⟨F,b,a,hb,ha,he.symm⟩⟩
  | refl => exact ⟨.refl,.refl⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact ⟨h₁.1.trans h₂.1,h₂.2.trans h₁.2⟩

theorem path {x y : X.F →ₐ[k] Ω} (h : Chain G x y) :
    ∃ (n : ℕ) (v : Fin (n+1) → X.F →ₐ[k] Ω),
      v 0 = x ∧ v (Fin.last n) = y ∧ ∀ i : Fin n, Link G (v i.castSucc) (v i.succ) := by
  have h' := (directed h).1
  clear h
  induction h' with
  | refl => exact ⟨0,fun _ => x,rfl,rfl,fun i => Fin.elim0 i⟩
  | @tail b y _ he ih =>
    obtain ⟨n,v,h₀,hl,hv⟩ := ih
    let w : Fin (n+1+1) → X.F →ₐ[k] Ω := Fin.snoc v y
    have hw (i : Fin (n+1)) : w i.castSucc = v i := Fin.snoc_castSucc _ _ _
    have hlast : w (Fin.last (n+1)) = y := Fin.snoc_last _ _
    refine ⟨n+1,w,(hw 0).trans h₀,hlast,fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hw,hl,Fin.succ_last,hlast]
      exact he
    · rw [hw,Fin.succ_castSucc,hw]
      exact hv j

def pull (c : Modification W X) : X.F ≃ₐ[k] W.F :=
  AlgEquiv.ofCommutes c.pull (fieldCompatibility c.projective.2 c.generic)

theorem resolve {Q : MapGraph π} (e : Q.Y.F →ₐ[k] X.F)
    (a : X.F →ₐ[k] Q.W.F) (ha : FieldMap Q.a.f a) (hb : FieldMap Q.b (a.comp e))
    (c : Modification W X) (g : W.S ⟶ Q.Y.S) (hc : Resolves Q c g) :
    FieldMap g ((pull c).toAlgHom.comp e) := by
  obtain ⟨T,b,d,h₁,h₂⟩ := hc
  have h : FieldMap (b.f ≫ c.f) ((pull b).toAlgHom.comp (pull c).toAlgHom) :=
    FieldMap.comp (show FieldMap c.f (pull c).toAlgHom from c.generic)
      (show FieldMap b.f (pull b).toAlgHom from b.generic)
  rw [h₁] at h
  have hd : FieldMap d.f (pull d).toAlgHom := d.generic
  have he := h.unique (ha.comp hd)
  have hf := hb.comp hd
  rw [← h₂] at hf
  have eq : (pull d).toAlgHom.comp (a.comp e) =
      (pull b).toAlgHom.comp ((pull c).toAlgHom.comp e) :=
    congrArg (fun f => AlgHom.comp f e) he.symm
  rw [eq] at hf
  let i := Spec.map (CommRingCat.ofHom (pull b).toAlgHom.toRingHom)
  have : IsIso (CommRingCat.ofHom (pull b).toAlgHom.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (pull b).bijective
  apply (cancel_epi i).mp
  change _ ≫ b.f ≫ g = Spec.map (CommRingCat.ofHom
    ((pull c).toAlgHom.comp e).toRingHom ≫ CommRingCat.ofHom (pull b).toAlgHom.toRingHom) ≫ _ at hf
  rw [Spec.map_comp,Category.assoc,← Category.assoc,b.generic,Category.assoc] at hf
  exact hf

theorem path_agrees {L : IntermediateField k X.F} (hl : ChainField G L)
    {n : ℕ} (v : Fin (n+1) → X.F →ₐ[k] Ω)
    (hv : ∀ i : Fin n, Link G (v i.castSucc) (v i.succ))
    (i : Fin (n+1)) (t : X.F) (ht : t ∈ L) : v i t = v 0 t := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    obtain ⟨F,a,b,ha,hb,he⟩ := hv j
    obtain ⟨u,hu⟩ := AlgHom.mem_fieldRange.mp ((hl t).mp ht F)
    rw [← ih,← ha,← hb,AlgHom.comp_apply,AlgHom.comp_apply,← hu]
    exact DFunLike.congr_fun he.symm u

end BCHM.NR.Links
end
