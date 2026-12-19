module

public import BCHM.Session5.MovField
public import BCHM.Session5.Incidence
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-! Each dominant null incidence forces the constant field to be a proper subfield. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X Y T U : Variety k}
attribute [local instance] Variety.scalars

theorem cancelExtension {R S : Type u} [Field R] [Field S] (i : R →+* S)
    {a b : Spec (.of R) ⟶ Spec (.of k)} (h : Spec.map (CommRingCat.ofHom i) ≫ a =
      Spec.map (CommRingCat.ofHom i) ≫ b) : a = b := by
  obtain ⟨a,rfl⟩ := Spec.map_surjective a
  obtain ⟨b,rfl⟩ := Spec.map_surjective b
  rw [← Spec.map_comp,← Spec.map_comp] at h
  have e := Spec.map_injective h
  exact congrArg Spec.map (CommRingCat.hom_ext <| RingHom.ext fun x =>
    i.injective (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x))

theorem factorsOpen (g : T.S ⟶ Y.S) (f : T.S ⟶ X.S)
    (hg : g ≫ Y.toSpec = T.toSpec) (hf : f ≫ X.toSpec = T.toSpec)
    {a : Y.F →ₐ[k] T.F} (ha : FieldMap g a)
    (b : Spec Y.S.functionField ⟶ X.S) (he : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ b =
      T.S.fromSpecStalk (genericPoint T.S) ≫ f) :
    ∃ O : T.S.Opens, (O : Set T.S).Nonempty ∧
      ∀ x ∈ O, ∀ y ∈ O, g x = g y → f x = f y := by
  have := varietyFiniteType X
  have hbk : b ≫ X.toSpec = Y.S.fromSpecStalk (genericPoint Y.S) ≫ Y.toSpec := by
    apply cancelExtension a.toRingHom
    rw [← Category.assoc,he,Category.assoc,hf,← Category.assoc,← ha,Category.assoc,hg]
  obtain ⟨V,hv,d,hd,hd'⟩ := spread_out_of_isGermInjective' Y.toSpec X.toSpec b hbk
  let A := g ⁻¹ᵁ V
  let η := genericPoint T.S
  have hη : η ∈ A := show g η ∈ V from ha.generic.symm ▸ hv
  have hpre : A.fromSpecStalkOfMem η hη ≫ g ∣_ V =
      Spec.map (CommRingCat.ofHom a.toRingHom) ≫ V.fromSpecStalkOfMem _ hv := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc,morphismRestrict_ι,Scheme.Opens.fromSpecStalkOfMem_ι_assoc,
      Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι]
    exact ha
  let r : T.S.PartialMap X.S := {
    domain := A
    dense_domain := A.isOpen.dense ⟨_,hη⟩
    hom := g ∣_ V ≫ d }
  have h : r.fromSpecStalkOfMem hη = f.toPartialMap.fromSpecStalkOfMem (x := η) trivial := by
    rw [Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap]
    change A.fromSpecStalkOfMem η hη ≫ g ∣_ V ≫ d = _
    rw [← Category.assoc,hpre,Category.assoc,← hd]
    exact he
  have := X.quasiProjective.isSeparated
  have : r.IsOver T.toSpec X.toSpec := by
    constructor
    change (g ∣_ V ≫ d) ≫ X.toSpec = A.ι ≫ T.toSpec
    rw [Category.assoc,hd',← Category.assoc,morphismRestrict_ι,Category.assoc,hg]
  have hrel := Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq _ _ _ _ h
  have e := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated T.toSpec X.toSpec hf).mp hrel
  have hall (t : A) : d ((g ∣_ V) t) = f t.val :=
    congrArg (fun u : A.toScheme ⟶ X.S => u t) e
  refine ⟨A,⟨η,hη⟩,fun x hx y hy hxy => ?_⟩
  refine (hall ⟨x,hx⟩).symm.trans ((congrArg d ?_).trans (hall ⟨y,hy⟩))
  exact Subtype.ext ((morphismRestrict_base_coe g V ⟨x,hx⟩).trans
    (hxy.trans (morphismRestrict_base_coe g V ⟨y,hy⟩).symm))

variable {π : X.S ⟶ U.S} {G : ℕ → Polarized π}

theorem incidenceMoves [Uncountable k] (F : Incidence G) (O : F.T.S.Opens)
    (ho : (O : Set F.T.S).Nonempty) :
    ¬ (∀ x ∈ O, ∀ y ∈ O, F.g x = F.g y → F.eval x = F.eval y) := by
  intro h
  have hd : DenseRange F.g := fun y => (genericPoint_specializes y).mem_closed
    isClosed_closure (subset_closure ⟨_,F.gField.generic⟩)
  obtain ⟨D,hD,hu⟩ := F.generic.pull F.g F.projective.2 hd
  obtain ⟨x,hx,hcl,hx'⟩ := avoidClosed D hD O ho
  obtain ⟨C,j,hj,he,-⟩ := hu x hcl hx'
  obtain ⟨u,hu⟩ := hj.ge (show x ∈ F.g ⁻¹' {F.g x} from rfl)
  have hη : j (genericPoint C.T.S) ∈ O :=
    ((genericPoint_specializes u).map j.continuous).mem_open O.isOpen (hu.symm ▸ hx)
  have heq : C.f (genericPoint C.T.S) = F.eval x := by
    rw [← he,Scheme.Hom.comp_apply]
    exact h _ hη x hx (hj.le (Set.mem_range_self _))
  have he' (t : C.T.S) : C.f t = F.eval x :=
    ((genericPoint_specializes t).map C.f.continuous).mem_closed
      (closedImage F.eval F.overK x hcl) heq
  obtain ⟨u,v,hne⟩ := C.nonconstant
  exact hne ((he' u).trans (he' v).symm)

theorem ChainField.proper [IsAlgClosed k] [Uncountable k] {L : IntermediateField k X.F}
    (hl : ChainField G L) (hp : ProjectiveOver π) (h : NullFamily G) : L ≠ ⊤ := by
  intro he
  obtain ⟨F⟩ := incidenceFamily hp G h
  have hm (z : X.F) : F.pt z ∈ F.param.fieldRange := (hl z).mp (he.symm ▸ trivial) F
  choose b hb using hm
  let e : X.F →+* F.B.F :=
    { toFun := b
      map_one' := F.param.injective ((hb 1).trans ((map_one F.pt).trans (map_one F.param).symm))
      map_mul' := fun x y => F.param.injective (by rw [hb,map_mul,map_mul,hb,hb])
      map_zero' := F.param.injective ((hb 0).trans ((map_zero F.pt).trans (map_zero F.param).symm))
      map_add' := fun x y => F.param.injective (by rw [hb,map_add,map_add,hb,hb]) }
  have hm : CommRingCat.ofHom e ≫ CommRingCat.ofHom F.param.toRingHom =
      CommRingCat.ofHom F.pt.toRingHom := CommRingCat.hom_ext (RingHom.ext hb)
  obtain ⟨O,ho,hn⟩ := factorsOpen F.g F.eval F.projective.2 F.overK F.gField
    (Spec.map (CommRingCat.ofHom e) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (by
      refine Eq.trans (Category.assoc _ _ _).symm ?_
      refine Eq.trans (congrArg (· ≫ X.S.fromSpecStalk (genericPoint X.S))
        (Spec.map_comp (CommRingCat.ofHom e) (CommRingCat.ofHom F.param.toRingHom)).symm) ?_
      rw [hm]
      exact F.evalField.symm)
  exact incidenceMoves F O ho hn

end BCHM.NR
