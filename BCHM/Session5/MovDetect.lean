module

public import BCHM.Session5.MovSpread
public import BCHM.Session5.Incidence
public import BCHM.Session5.MovProper
public import BCHM.Session5.MovStrict
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.SpreadingOut

/-! A generic constant-field map contracts the members of each incidence
meeting a dense open in the total family. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X Y T U : Variety k}
attribute [local instance] Variety.scalars

theorem partialFactors (g : T.S ⟶ Y.S) (f : T.S.PartialMap X.S)
    (hg : g ≫ Y.toSpec = T.toSpec)
    (hf : f.fromFunctionField ≫ X.toSpec = T.S.fromSpecStalk (genericPoint T.S) ≫ T.toSpec)
    {a : Y.F →ₐ[k] T.F} (ha : FieldMap g a)
    (b : Spec Y.S.functionField ⟶ X.S) (he : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ b =
      f.fromFunctionField) :
    ∃ O : T.S.Opens, (O : Set T.S).Nonempty ∧ ∃ hO : O ≤ f.domain,
      ∀ (x y : O), g x.val = g y.val →
        f.hom ⟨x.val,hO x.property⟩ = f.hom ⟨y.val,hO y.property⟩ := by
  have := varietyFiniteType X
  have hbk : b ≫ X.toSpec = Y.S.fromSpecStalk (genericPoint Y.S) ≫ Y.toSpec := by
    apply cancelExtension a.toRingHom
    rw [← Category.assoc,he,hf,← Category.assoc,← ha,Category.assoc,hg]
  obtain ⟨V,hv,d,hd,-⟩ := spread_out_of_isGermInjective' Y.toSpec X.toSpec b hbk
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
  have h : r.fromFunctionField = f.fromFunctionField := by
    change A.fromSpecStalkOfMem η hη ≫ g ∣_ V ≫ d = _
    rw [← Category.assoc,hpre,Category.assoc,← hd]
    exact he
  obtain ⟨O,hO,hr,hf',e⟩ := Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq _ _ _ _ h
  have hall (t : O) : d ((g ∣_ V) ⟨t.val,hr t.property⟩) = f.hom ⟨t.val,hf' t.property⟩ :=
    by
      have ht := congrArg (fun u : O.toScheme ⟶ X.S => u t) e
      change r.hom (T.S.homOfLE hr ⟨t.val,t.property⟩) =
        f.hom (T.S.homOfLE hf' ⟨t.val,t.property⟩) at ht
      rw [Scheme.homOfLE_apply',Scheme.homOfLE_apply'] at ht
      exact ht
  refine ⟨O,hO.nonempty,hf',fun x y hxy => ?_⟩
  refine (hall x).symm.trans ((congrArg d ?_).trans (hall y))
  exact Subtype.ext ((morphismRestrict_base_coe g V ⟨x.val,hr x.property⟩).trans
    (hxy.trans (morphismRestrict_base_coe g V ⟨y.val,hr y.property⟩).symm))

variable {π : X.S ⟶ U.S} {G : ℕ → Polarized π}
variable (Q : MapGraph π) (F : Incidence G)

theorem incidenceComparison (hp : ProjectiveOver π) (e : Q.Y.F →ₐ[k] X.F) (a : X.F →ₐ[k] Q.W.F)
    (ha : FieldMap Q.a.f a) (hb : FieldMap Q.b (a.comp e))
    (hl : ChainField G e.fieldRange) :
    ∃ (A : F.T.S.Opens) (O : X.S.Opens), (A : Set F.T.S).Nonempty ∧
      A ≤ F.eval ⁻¹ᵁ O ∧ IsIso (Q.a.f ∣_ O) ∧
      ∀ x ∈ A, ∀ y ∈ A, F.g x = F.g y → ∀ u v, Q.a.f u = F.eval x →
        Q.a.f v = F.eval y → Q.b u = Q.b v := by
  have := isProper_of_isProjectiveMorphism Q.a.f Q.a.projective.1
  obtain ⟨O,⟨x,hx⟩,hi⟩ := isoOpenOfBirational Q.a.f Q.a.birational
  let A := F.eval ⁻¹ᵁ O
  let η := genericPoint F.T.S
  have hη : η ∈ A := show F.eval η ∈ O from
    F.evalField.generic.symm ▸ (genericPoint_specializes x).mem_open O.isOpen hx
  let l := F.eval ∣_ O ≫ inv (Q.a.f ∣_ O) ≫ (Q.a.f ⁻¹ᵁ O).ι
  have hlift : l ≫ Q.a.f = A.ι ≫ F.eval := by
    unfold l
    rw [Category.assoc,Category.assoc,← morphismRestrict_ι,
      IsIso.inv_hom_id_assoc,morphismRestrict_ι]
  let f : F.T.S.PartialMap Q.Y.S := {
    domain := A
    dense_domain := A.isOpen.dense ⟨_,hη⟩
    hom := l ≫ Q.b }
  let α : X.F →ₐ[k] Q.W.F :=
    { toRingHom := Q.a.pull.toRingHom, commutes' := fieldCompatibility Q.a.projective.2 Q.a.generic }
  let a' : X.F ≃ₐ[k] Q.W.F := AlgEquiv.ofBijective α Q.a.pull.bijective
  have haa : a = a'.toAlgHom := ha.unique (show FieldMap Q.a.f a'.toAlgHom from Q.a.generic)
  let r := F.pt.comp a'.symm.toAlgHom
  have hr : r.comp a = F.pt := by
    rw [haa]
    exact AlgHom.ext fun t => congrArg F.pt (a'.symm_apply_apply t)
  let w := Spec.map (CommRingCat.ofHom r.toRingHom) ≫
    Q.W.S.fromSpecStalk (genericPoint Q.W.S)
  let z := A.fromSpecStalkOfMem η hη ≫ l
  have hw : w ≫ Q.a.f = F.T.S.fromSpecStalk η ≫ F.eval := by
    unfold w
    rw [Category.assoc,ha,← Category.assoc,← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (r.comp a).toRingHom) ≫ _ = _
    rw [hr]
    exact F.evalField.symm
  have hz : z ≫ Q.a.f = F.T.S.fromSpecStalk η ≫ F.eval := by
    unfold z
    rw [Category.assoc,hlift,Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  let t := A.fromSpecStalkOfMem η hη ≫ F.eval ∣_ O
  have ht : t ≫ O.ι = F.T.S.fromSpecStalk η ≫ F.eval := by
    unfold t
    rw [Category.assoc,morphismRestrict_ι,Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  have e' : z = w := by
    have hpb := isPullback_morphismRestrict Q.a.f O
    have he' : hpb.lift t z (ht.trans hz.symm) = hpb.lift t w (ht.trans hw.symm) := by
      apply (cancel_mono (Q.a.f ∣_ O)).mp
      rw [hpb.lift_fst,hpb.lift_fst]
    rw [← hpb.lift_snd t z (ht.trans hz.symm),he',hpb.lift_snd]
  have hk : f.fromFunctionField ≫ Q.Y.toSpec =
      F.T.S.fromSpecStalk η ≫ F.T.toSpec := by
    have hQ : Q.b ≫ Q.Y.toSpec = Q.a.f ≫ X.toSpec := by
      rw [← Q.projective.2,← Category.assoc,Q.compatible,Category.assoc,
        hp.2]
    change (A.fromSpecStalkOfMem η hη ≫ l ≫ Q.b) ≫ _ = _
    rw [← Category.assoc,Category.assoc,hQ,← Category.assoc,hz,Category.assoc,F.overK]
  let c := F.pt.comp e
  have hm (t : Q.Y.F) : c t ∈ F.param.fieldRange := (hl _).mp ⟨t,rfl⟩ F
  let m : Q.Y.F →+* F.B.F := F.param.equivFieldRange.symm.toAlgHom.toRingHom.comp
    (c.toRingHom.codRestrict F.param.fieldRange hm)
  have hcomp : CommRingCat.ofHom m ≫ CommRingCat.ofHom F.param.toRingHom =
      CommRingCat.ofHom (a.comp e).toRingHom ≫ CommRingCat.ofHom r.toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    have h := congrArg Subtype.val (F.param.equivFieldRange.apply_symm_apply ⟨c t,hm t⟩)
    exact h.trans (DFunLike.congr_fun hr (e t)).symm
  let b := Spec.map (CommRingCat.ofHom m) ≫ Q.Y.S.fromSpecStalk (genericPoint Q.Y.S)
  have h : Spec.map (CommRingCat.ofHom F.param.toRingHom) ≫ b = f.fromFunctionField := by
    change _ = A.fromSpecStalkOfMem η hη ≫ l ≫ Q.b
    unfold b
    rw [← Category.assoc,← Spec.map_comp,hcomp,Spec.map_comp,Category.assoc,← hb,
      ← Category.assoc]
    change w ≫ Q.b = _
    rw [← e']
    exact Category.assoc _ _ _
  obtain ⟨V,hv,hv',h⟩ := partialFactors F.g f F.projective.2 hk F.gField b h
  refine ⟨V,O,hv,hv',hi,fun x hx y hy hxy u v hu hv => ?_⟩
  have ht (s : V) : Q.a.f (l ⟨s.val,hv' s.property⟩) = F.eval s.val :=
    congrArg (fun m : A.toScheme ⟶ X.S => m ⟨s.val,hv' s.property⟩) hlift
  have he (s : V) (w : Q.W.S) (hw : Q.a.f w = F.eval s.val) :
      w = l ⟨s.val,hv' s.property⟩ :=
    graphPointUnique Q O ((ht s).symm ▸ (show F.eval s.val ∈ O from hv' s.property))
      (hw.trans (ht s).symm)
  rw [he ⟨x,hx⟩ _ hu,he ⟨y,hy⟩ _ hv]
  exact h ⟨x,hx⟩ ⟨y,hy⟩ hxy

theorem incidenceDetection [Uncountable k] (hp : ProjectiveOver π)
    (e : Q.Y.F →ₐ[k] X.F) (a : X.F →ₐ[k] Q.W.F)
    (ha : FieldMap Q.a.f a) (hb : FieldMap Q.b (a.comp e))
    (hl : ChainField G e.fieldRange) :
    VeryGeneral F.B fun y => ∀ (C : Curve X) (j : C.T.S ⟶ F.T.S),
      Set.range j = F.g ⁻¹' {y} → j ≫ F.eval = C.f → Contracted Q C := by
  obtain ⟨A,O,hA,hle,hi,h⟩ := incidenceComparison Q F hp e a ha hb hl
  have hvg : VeryGeneral F.T fun x => x ∈ A := by
    refine ⟨fun _ => (A : Set F.T.S)ᶜ,fun _ => ⟨A.isOpen.isClosed_compl,?_⟩,
      fun _ _ h => not_not.mp (h 0)⟩
    obtain ⟨x,hx⟩ := hA
    exact fun e => e.ge (Set.mem_univ x) hx
  have hd : DenseRange F.g := fun y => (genericPoint_specializes y).mem_closed
    isClosed_closure (subset_closure ⟨_,F.gField.generic⟩)
  apply (hvg.push F.g F.projective.2 hd).imp
  rintro _ ⟨x,hc,rfl,hx⟩ C j hj he
  obtain ⟨u,hu⟩ := hj.ge (show x ∈ F.g ⁻¹' {F.g x} from rfl)
  let η := genericPoint C.T.S
  have hη : j η ∈ A :=
    ((genericPoint_specializes u).map j.continuous).mem_open A.isOpen (hu.symm ▸ hx)
  have hη' : C.f η ∈ O := by
    rw [← he,Scheme.Hom.comp_apply]
    exact hle hη
  have := isProper_of_isProjectiveMorphism Q.a.f Q.a.projective.1
  obtain ⟨l,hl⟩ := liftCurveOverOpen C Q.a.f O hη'
  have hall (w : C.T.S) : Q.a.f (l w) = F.eval (j w) :=
    congrArg (fun u : C.T.S ⟶ X.S => u w) (hl.trans he.symm)
  have heq : Q.b (l η) = Q.b (l u) := h _ hη x hx (hj.le (Set.mem_range_self _)) _ _
    (hall η) ((hall u).trans (congrArg F.eval hu))
  have hc' : IsClosed ({Q.b (l u)} : Set Q.Y.S) := by
    have hv : Q.b ≫ Q.Y.toSpec = Q.a.f ≫ X.toSpec := by
      rw [← Q.projective.2,← Category.assoc,Q.compatible,Category.assoc,hp.2]
    apply NR.closedImage Q.b (hv.trans Q.a.projective.2)
    have hu' : Q.a.f (l u) = F.eval x := (hall u).trans (congrArg F.eval hu)
    have hpre : Q.a.f ⁻¹' {F.eval x} = {l u} := by
      ext t
      exact ⟨fun ht => graphPointUnique Q O
        (hu'.symm ▸ (show F.eval x ∈ O from hle hx))
        ((show Q.a.f t = F.eval x from ht).trans hu'.symm),
        fun h => (show t = l u from h).symm ▸ hu'⟩
    rw [← hpre]
    exact (NR.closedImage F.eval F.overK x hc).preimage Q.a.f.continuous
  have hf (t : C.T.S) : Q.b (l t) = Q.b (l u) :=
    ((genericPoint_specializes t).map (l ≫ Q.b).continuous).mem_closed hc' heq
  exact ⟨l,⟨hl,O,hη',hi⟩,fun y z => (hf y).trans (hf z).symm⟩

end BCHM.NR
end

/-! Failure to contract a very general null curve would give an
incidence with the same failure. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
attribute [local instance] Variety.scalars

theorem detectAll [IsAlgClosed k] [Uncountable k] (hp : ProjectiveOver π)
    (G : ℕ → Polarized π) (Q : MapGraph π) (e : Q.Y.F →ₐ[k] X.F)
    (a : X.F →ₐ[k] Q.W.F) (ha : FieldMap Q.a.f a) (hb : FieldMap Q.b (a.comp e))
    (hl : ChainField G e.fieldRange) :
    VeryGeneral X fun x => ∀ C : Curve X, Meets C x → NullCurve G C → Contracted Q C := by
  by_contra hn
  have h : ¬ VeryGeneral X (fun x => ∀ C : Curve X, Meets C x → ¬ Wanted G Q True C) := by
    intro h
    exact hn (h.imp fun x hx C hm hc => by_contra fun hq => hx C hm ⟨hc,fun _ => hq⟩)
  obtain ⟨F,hF⟩ := incidenceFamilyWith G (fun C => True → ¬ Contracted Q C)
    (wantedFamily hp G Q True h)
  obtain ⟨Z,hZ,hh⟩ := hF.inter (incidenceDetection Q F hp e a ha hb hl)
  obtain ⟨b,_,hc,hm⟩ := avoidClosed Z hZ ⊤ ⟨genericPoint F.B.S,trivial⟩
  obtain ⟨⟨C,j,hj,he,_,hn⟩,h⟩ := hh b hc hm
  exact hn trivial (h C j hj he)

end BCHM.NR
end
