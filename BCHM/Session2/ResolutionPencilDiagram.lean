module

public import BCHM.Session2.ResolutionPencilTransport
public import BCHM.Session2.ResolutionPencilImage
import BCHM.Session3.FlipOpen
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! The two generic points agree over the base open. We form the
commutative diagram of spectra of function fields before taking the
closure of their graph. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.PencilGraph
open Session3
variable {k : Type u} [Field k] {X Y Z W U R : Variety k}

theorem spec (f : X.S ⟶ Z.S) (g : Y.S ⟶ Z.S) (e : Y.F ≃+* X.F)
    (h : f (genericPoint X.S) = g (genericPoint Y.S))
    (he : ∀ (t : Z.F) (b : Y.F), RestrictsFunction g t b → RestrictsFunction f t (e b)) :
    generic X ≫ f = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ generic Y ≫ g := by
  let a := f.stalkMap (genericPoint X.S)
  let b := g.stalkMap (genericPoint Y.S)
  have aux (x y : Z.S) (a : Z.S.presheaf.stalk x ⟶ X.S.functionField)
      (b : Z.S.presheaf.stalk y ⟶ Y.S.functionField) (h : x = y)
      (ha : ∀ r, RestrictsFunction f (algebraMap _ Z.S.functionField r) (a r))
      (hb : ∀ r, RestrictsFunction g (algebraMap _ Z.S.functionField r) (b r)) :
      Spec.map a ≫ Z.S.fromSpecStalk x =
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map b ≫ Z.S.fromSpecStalk y := by
    subst y
    have h' : a = b ≫ CommRingCat.ofHom e.toRingHom := CommRingCat.hom_ext
      (RingHom.ext fun r => restrictUnique (ha r) (he _ _ (hb r)))
    erw [h',Spec.map_comp,Category.assoc]
  unfold generic
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk,← Scheme.SpecMap_stalkMap_fromSpecStalk g]
  exact aux _ _ a b h (fun r => ⟨_,rfl,rfl⟩) (fun r => ⟨_,rfl,rfl⟩)

theorem composite {f : X.S ⟶ Y.S} {g : Y.S ⟶ Z.S} {t : Z.F} {s : Y.F} {b : X.F}
    (hr : Reg ((f ≫ g) (genericPoint X.S)) t)
    (hs : RestrictsFunction g t s) (hb : RestrictsFunction f s b) :
    RestrictsFunction (f ≫ g) t b := by
  obtain ⟨r,rfl⟩ := hr
  have h := restrictUnique (Session1.restrict_germ g (f (genericPoint X.S)) r) hs
  refine ⟨r,rfl,?_⟩
  rw [Scheme.Hom.stalkMap_comp]
  exact restrictUnique (show RestrictsFunction f s
    (f.stalkMap (genericPoint X.S) (g.stalkMap _ r)) from ⟨_,h,rfl⟩) hb

variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}
  {G : Cut C} {B : Pencil J} {T : PencilModel B G}

theorem restricted (ht : T.Compares) {j : Z.S ⟶ B.V.S}
    (a : Modification Y Z) (e : B.Y.F ≃+* Y.F)
    (he : ∀ t, RestrictsFunction (a.f ≫ j) t (e (B.f.pull t)))
    {L : Prime Y} (hl : B.f.f B.E.val = j (a.f L.val)) (ν : Normalization L U)
    (σ : T.U.F ≃+* U.F)
    (hσ : ∀ t s, RestrictsFunction T.ν.ι t s → RestrictsFunction ν.ι (e t) (σ s))
    (i : R.S ⟶ T.R.T.S) [IsOpenImmersion i] [IsDominant i] :
    ∀ (t : B.V.F) (b : U.F), RestrictsFunction (ν.ι ≫ a.f ≫ j) t b →
      RestrictsFunction (i ≫ T.π) t (dominantFunctionFieldMap i (T.field (σ.symm b))) := by
  intro t b h
  have hx : Reg (B.f.f B.E.val) t := by
    rw [hl,← ν.generic]
    obtain ⟨r,hr,_⟩ := h
    exact ⟨r,hr⟩
  have hx' : Reg (T.π (genericPoint T.R.T.S)) t := by rw [PencilRoots.generic ht]; exact hx
  obtain ⟨r,hr⟩ := hx'
  let z : T.R.T.F := T.π.stalkMap (genericPoint T.R.T.S) r
  have hz : RestrictsFunction T.π t z := ⟨r,hr,rfl⟩
  have hs := hσ _ _ (PencilRoots.residue ht hx hz)
  have h' : Reg ((ν.ι ≫ a.f ≫ j) (genericPoint U.S)) t := by
    rw [Scheme.Hom.comp_apply,ν.generic,Scheme.Hom.comp_apply,← hl]
    exact hx
  have hb := restrictUnique h (composite h' (he t) hs)
  rw [hb,σ.symm_apply_apply,T.field.apply_symm_apply]
  exact composite (by rw [Scheme.Hom.comp_apply,genericPoint_eq_of_isOpenImmersion i,
    PencilRoots.generic ht];exact hx) hz (restrictsDominant i z)

end BCHM.Comparison.PencilGraph
end
end
