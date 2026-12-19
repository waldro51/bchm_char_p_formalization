module

public import BCHM.Session5.DesFlattenBase
public import BCHM.Session5.DesWeightedIndex
import BCHM.Session1.BoundedAmple
import BCHM.Session1.Cover
import BCHM.Session1.FrameRelations
import BCHM.Session1.JetLength
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB Flatten
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {Y V : Variety k} {g : Y.S ⟶ V.S}


lemma oftenOpen (O : Y.S.Opens) (hO : genericPoint Y.S ∈ O) :
    ∀ᶠ P : Prime Y in cofinite, P.val ∈ O := by
  have := Y.compact
  have : AlgebraicGeometry.IsNoetherian Y.S := {}
  have : Nonempty O := ⟨⟨_,hO⟩⟩
  refine eventually_cofinite.mpr (((Stacks.Chow.finite_notMem_coheight_eq_one O).preimage
    Subtype.val_injective.injOn).subset ?_)
  exact fun P hP => ⟨hP,P.property⟩

lemma oftenGerm (a : V.F) (hg : g (genericPoint Y.S) = genericPoint V.S) :
    ∀ᶠ P : Prime Y in cofinite, ∃ v : V.S.presheaf.stalk (g P.val),
      algebraMap (V.S.presheaf.stalk (g P.val)) V.S.functionField v = a := by
  obtain ⟨U,hU,s,hs⟩ := V.S.presheaf.germ_exist (x := genericPoint V.S) a
  have : Nonempty U := ⟨⟨_,hU⟩⟩
  filter_upwards [oftenOpen (g ⁻¹ᵁ U) (show g _ ∈ U from hg.symm ▸ hU)] with P hp
  exact ⟨_,(V.S.algebraMap_germ_eq_germToFunctionField (show g P.val ∈ U from hp) s).trans hs⟩

/-- A rational function specializes to an element of the residue field of the base. -/
def SpecializesFrom (g : Y.S ⟶ V.S) (y : Y.S) (a : Y.F) : Prop :=
  ∃ u : Y.S.presheaf.stalk y, algebraMap (Y.S.presheaf.stalk y) Y.S.functionField u = a ∧
    ∃ b, g.residueFieldMap y b = Y.S.residue y u

lemma liftFrom {y : Y.S} {a : Y.F} {u : V.S.presheaf.stalk (g y)}
    (hu : algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (g.stalkMap y u) = a) :
    SpecializesFrom g y a :=
  ⟨_,hu,V.S.residue (g y) u,DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap g y)) u⟩

lemma specializesSimple [Algebra V.F Y.F] (hg : g (genericPoint Y.S) = genericPoint V.S)
    (h : ∀ a b, RestrictsFunction g a b ↔ algebraMap V.F Y.F a = b)
    {t a : Y.F} (ha : a ∈ IntermediateField.adjoin V.F ({t} : Set Y.F)) :
    ∀ᶠ P : Prime Y in cofinite, SpecializesFrom g P.val t → SpecializesFrom g P.val a := by
  induction ha using IntermediateField.adjoin_induction V.F with
  | mem x hx => obtain rfl : x = t := hx; exact .of_forall fun _ h => h
  | algebraMap c =>
    filter_upwards [oftenGerm c hg] with P hp
    intro _
    obtain ⟨v,hv⟩ := hp
    apply liftFrom (u := v)
    rw [← hv]
    exact ((h _ _).mp (restrict_germ g P.val v)).symm
  | add a b _ _ ha hb =>
    filter_upwards [ha,hb] with P h₁ h₂
    intro ht
    obtain ⟨u,hu,c,hc⟩ := h₁ ht
    obtain ⟨v,hv,d,hd⟩ := h₂ ht
    exact ⟨u+v,by rw [map_add,hu,hv],c+d,by rw [map_add,map_add,hc,hd]⟩
  | mul a b _ _ ha hb =>
    filter_upwards [ha,hb] with P h₁ h₂
    intro ht
    obtain ⟨u,hu,c,hc⟩ := h₁ ht
    obtain ⟨v,hv,d,hd⟩ := h₂ ht
    exact ⟨u*v,by rw [map_mul,hu,hv],c*d,by rw [map_mul,map_mul,hc,hd]⟩
  | inv a _ ha =>
    by_cases hz : a = 0
    · simp only [hz,inv_zero] at ha ⊢
      exact ha
    filter_upwards [ha,oftenGerm (V := Y) (g := 𝟙 Y.S) a⁻¹ rfl] with P h₁ h₂
    intro ht
    obtain ⟨u,hu,c,hc⟩ := h₁ ht
    obtain ⟨v,hv⟩ := h₂
    change Y.S.presheaf.stalk P.val at v
    change algebraMap (Y.S.presheaf.stalk P.val) Y.S.functionField v = a⁻¹ at hv
    have he : u * v = 1 := by
      apply FaithfulSMul.algebraMap_injective _ Y.S.functionField
      rw [map_mul,hu,hv,mul_inv_cancel₀ hz,map_one]
    have hres := congrArg (Y.S.residue P.val) he
    rw [map_mul,map_one,← hc] at hres
    exact ⟨v,hv,c⁻¹,by rw [map_inv₀]; exact inv_eq_of_mul_eq_one_right hres⟩

open MvPolynomial
set_option maxHeartbeats 1000000 in
lemma specializesRelation {σ : Type*} [Algebra V.F Y.F]
    (hg : g (genericPoint Y.S) = genericPoint V.S)
    (h : ∀ a b, RestrictsFunction g a b ↔ algebraMap V.F Y.F a = b)
    (t : Y.F) (x : σ → Y.F) (F : IntermediateField V.F Y.F)
    (p : MvPolynomial σ F) (hp : p ≠ 0) (he : p.eval₂ (algebraMap F Y.F) x = 0)
    (had : F = IntermediateField.adjoin V.F ({t} : Set Y.F)) :
    ∀ᶠ P : Prime Y in cofinite, SpecializesFrom g P.val t →
      ∀ u : σ → Y.S.presheaf.stalk P.val,
        (∀ j, algebraMap (Y.S.presheaf.stalk P.val) Y.S.functionField (u j) = x j) →
        letI := (g.residueFieldMap P.val).hom.toAlgebra
        ¬ AlgebraicIndependent (V.S.residueField (g P.val))
          (fun j => Y.S.residue P.val (u j)) := by
  obtain ⟨i,hi⟩ := support_nonempty.mpr hp
  let c (d : p.support) := p.coeff d.val / p.coeff i
  have hc (d : p.support) : (c d).val ∈ IntermediateField.adjoin V.F ({t} : Set Y.F) := by
    rw [← had]; exact (c d).property
  filter_upwards [eventually_all.mpr fun d => specializesSimple hg h (hc d)] with P hP
  intro ht u hu
  choose v hv b hb using fun d => hP d ht
  let j : p.support := ⟨i,hi⟩
  have h₁ : v j = 1 := by
    apply FaithfulSMul.algebraMap_injective _ Y.S.functionField
    rw [hv,map_one]
    exact congrArg Subtype.val (div_self (mem_support_iff.mp hi))
  have h₂ : b j = 1 := by
    apply (g.residueFieldMap P.val).hom.injective
    change g.residueFieldMap P.val (b j) = _
    rw [hb,h₁,map_one,map_one]
  letI := (g.residueFieldMap P.val).hom.toAlgebra
  refine dependent p.support b _ ⟨j,h₂⟩ ?_
  have hz : ∑ d : p.support, v d * ∏ l ∈ d.val.support, u l ^ d.val l = 0 := by
    apply FaithfulSMul.algebraMap_injective _ Y.S.functionField
    simp only [map_sum,map_mul,hv,map_prod,map_pow,hu,map_zero]
    have eq := congrArg (· / (p.coeff i).val) (evalRelation _ p x he)
    rw [Finset.sum_div,zero_div] at eq
    refine Eq.trans (Finset.sum_congr rfl (fun d _ => ?_)) eq
    change algebraMap F Y.F (c d) * _ = _
    rw [show c d = p.coeff d.val / p.coeff i from rfl,map_div₀,div_mul_eq_mul_div]
    rfl
  have hres (d : p.support) :
      algebraMap (V.S.residueField (g P.val)) (Y.S.residueField P.val) (b d) =
        Y.S.residue P.val (v d) := hb d
  have h₃ := congrArg (Y.S.residue P.val) hz
  simp only [map_sum,map_mul,map_prod,map_pow,map_zero] at h₃
  simp only [hres]
  exact h₃

lemma fewerRelations {K L : Type u} [Field K] [Field L] [Algebra K L] {r : ℕ}
    (hd : Algebra.trdeg K L = r+1) {t : L} (ht : ¬ IsAlgebraic K t)
    (F : IntermediateField K L) (hF : t ∈ F) (x : Fin (r+1) → L) :
    ∃ p : MvPolynomial (Fin (r+1)) F, p ≠ 0 ∧ p.eval₂ (algebraMap F L) x = 0 := by
  have hpos : 1 ≤ Algebra.trdeg K F := by
    apply Cardinal.one_le_iff_ne_zero.mpr
    intro h
    have := trdeg_eq_zero_iff.mp h
    exact ht ((Algebra.IsAlgebraic.isAlgebraic (R := K) (⟨t,hF⟩ : F)).algHom F.val)
  by_contra! h'
  have hi : AlgebraicIndependent F x :=
    algebraicIndependent_iff.mpr fun p hp => by_contra fun hn => h' p hn hp
  have hl := hi.lift_cardinalMk_le_trdeg
  have hw : ((r:Cardinal.{u})+1) ≤ Algebra.trdeg F L := by simpa using hl
  have h := add_le_add hpos hw
  rw [trdeg_add_eq,hd,add_comm 1] at h
  exact Nat.not_succ_le_self (r+1) (by exact_mod_cast h)

set_option maxHeartbeats 1000000 in
lemma horizontal {r : ℕ} [Algebra V.F Y.F]
    (hp : IsHProjective Y.toSpec) (hk : g ≫ V.toSpec = Y.toSpec)
    (hg : g (genericPoint Y.S) = genericPoint V.S)
    (h : ∀ a b, RestrictsFunction g a b ↔ algebraMap V.F Y.F a = b)
    (hd : Algebra.trdeg V.F Y.F = r+1)
    (hd' : topologicalKrullDim Y.S = topologicalKrullDim V.S + ((r+1 : ℕ) : WithBot ℕ∞))
    {t : Y.F} (ht : ¬ IsAlgebraic V.F t) :
    ∀ᶠ P : Prime Y in cofinite, SpecializesFrom g P.val t → g P.val = genericPoint V.S := by
  obtain ⟨C,hC⟩ := chartExists hp (genericPoint Y.S)
  let F := IntermediateField.adjoin V.F ({t} : Set Y.F)
  have htF : t ∈ F := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  choose p hne he using fun i : Fin (r+1) → C.S =>
    fewerRelations hd ht F htF (C.coordinates ∘ i)
  filter_upwards [oftenOpen _ hC,
    eventually_all.mpr fun i => specializesRelation hg h t _ F (p i) (hne i) (he i) rfl]
    with P hp' hP
  intro hs
  let := (g.residueFieldMap P.val).hom.toAlgebra
  let x (j : C.S) := Y.S.residue P.val (C.values P.val hp' j)
  have hx : IntermediateField.adjoin (V.S.residueField (g P.val)) (Set.range x) = ⊤ := by
    apply Flatten.generated
    intro R hR u v hv hc
    apply C.determines ⟨_,hp'⟩
    · intro c
      let := residueScalar V (g P.val)
      let := residueScalar Y P.val
      rw [← residueComm hk P.val c]
      exact hv _
    exact hc
  have hl := pointDimension (r := r) hk P.val (trdegBound _ hx (fun i => hP i hs
    (C.values P.val hp' ∘ i) (fun j =>
      Y.S.algebraMap_germ_eq_germToFunctionField hp' (i j).val)))
  by_contra hη
  have hpos : 1 ≤ Order.coheight (g P.val) := Order.one_le_iff_ne_zero.mpr fun e => by
    have hη' := genericPoint_specializes (g P.val)
    exact hη ((Scheme.le_iff_specializes.mp (Order.coheight_eq_zero.mp e
      (Scheme.le_iff_specializes.mpr hη'))).antisymm hη').eq
  have hle : topologicalKrullDim (closure ({g P.val} : Set V.S)) + 1 ≤
      topologicalKrullDim V.S := by
    rw [GeneralFibre.codim (g P.val)]
    exact add_le_add le_rfl (WithBot.coe_le_coe.mpr hpos)
  have hbad : topologicalKrullDim V.S + ((r+1 : ℕ) : WithBot ℕ∞) ≤
      topologicalKrullDim V.S + (r : WithBot ℕ∞) := by
    rw [← hd',GeneralFibre.codim P.val,P.property]
    refine (add_le_add hl le_rfl).trans ?_
    rw [show (↑(1:ℕ∞) : WithBot ℕ∞) = 1 from rfl,add_right_comm]
    exact add_le_add hle le_rfl
  rw [dimensionNat V] at hbad
  generalize ((topologicalKrullDim V.S).unbotD 0).toNat = m at hbad
  exact Nat.not_succ_le_self (m+r) (by exact_mod_cast hbad)

end BCHM.NV.Increment.Pencil
end

/-! A finite pullback of a very ample system has a pencil nonconstant
on the generic fibre of every positive-dimensional fibration. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y V : Variety k} {f : Y.S ⟶ X.S} {H : Divisor X}

lemma finiteAlgebraic {R A K L : Type u} [CommRing R] [CommRing A] [Field K] [Field L]
    [Algebra K L] (p : R →+* A) (q : A →+* L)
    (hp : p.Finite) (hq : ∀ r, q (p r) ∈ algebraicClosure K L) :
    ∀ a, q a ∈ algebraicClosure K L := by
  let := p.toAlgebra
  let F := algebraicClosure K L
  let r := (q.comp p).codRestrict F hq
  intro a
  have hi : _root_.IsIntegral R a := hp.to_isIntegral a
  exact mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic_iff K F).mpr
      (hi.map_of_comp_eq r q (RingHom.ext fun _ => rfl)).isAlgebraic)

lemma chartAlgebraic [Algebra V.F Y.F]
    (U : Y.S.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (h : ∀ a, Y.S.germToFunctionField U a ∈ algebraicClosure V.F Y.F) :
    Algebra.IsAlgebraic V.F Y.F := by
  let y : U := ⟨genericPoint Y.S,
    (genericPoint_spec Y.S).mem_open_set_iff U.isOpen |>.mpr
      ⟨(Classical.arbitrary U).val,Set.mem_univ _,(Classical.arbitrary U).property⟩⟩
  let M := (hU.primeIdealOf y).asIdeal.primeCompl
  have : IsLocalization M Y.F := hU.isLocalization_stalk y
  constructor
  intro a
  obtain ⟨⟨s,t⟩,he⟩ := IsLocalization.surj M a
  have ht := (IsLocalization.map_units Y.F t).ne_zero
  have ha : a = (algebraMap Γ(Y.S,U) Y.F s) / (algebraMap Γ(Y.S,U) Y.F t.val) :=
    (eq_div_iff ht).mpr he
  rw [ha]
  exact mem_algebraicClosure_iff.mp (div_mem (h s) (h t.val))

lemma scalarPullback (hk : f ≫ X.toSpec = Y.toSpec) (c : k) :
    RestrictsFunction f (algebraMap k X.F c) (algebraMap k Y.F c) := by
  let η := genericPoint Y.S
  let a := (Scheme.ΓSpecIso (.of k)).inv c
  refine ⟨X.S.presheaf.germ ⊤ (f η) trivial (X.toSpec.appTop a),
    X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _,?_⟩
  refine (f.germ_stalkMap_apply ⊤ η (Opens.mem_top _) (X.toSpec.appTop a)).trans ?_
  change _ = Y.S.germToFunctionField ⊤ (Y.toSpec.appTop a)
  rw [← hk,Scheme.Hom.comp_appTop]
  rfl

def BaseFree (D : Divisor Y) : Prop :=
  ∀ y : Y.S, ∃ s, IsSection D ⊤ 1 s ∧ GeneratesAt D 1 s y

def Varies (D : Divisor Y) (V : Variety k) [Algebra V.F Y.F] : Prop :=
  ∀ t : Y.F, t ≠ 0 → ∃ s, IsSection D ⊤ 1 s ∧ ¬ IsAlgebraic V.F (s/t)

lemma affineSystem (hh : VeryAmple H) : AffineSystem H := by
  obtain ⟨hc,n,s,hs,hg,h⟩ := hh
  refine ⟨hc,fun x => ?_⟩
  obtain ⟨i,hi⟩ := hg x
  obtain ⟨O,_,ha,he,_⟩ := h i
  exact ⟨_,O,(he _).mpr hi,(hs i).1,(hs i).2,ha,he⟩

set_option maxHeartbeats 1500000 in
lemma finiteSystem [Algebra V.F Y.F] [IsScalarTower k V.F Y.F]
    (hx : IsNormal X.S) (hy : IsNormal Y.S) [AlgebraicGeometry.IsFinite f]
    (hk : f ≫ X.toSpec = Y.toSpec) (hh : VeryAmple H) (hd : 0 < Algebra.trdeg V.F Y.F) :
    ∃ G, RestrictsCartier f H G ∧ BaseFree G ∧ Varies G V := by
  have hA := affineSystem hh
  obtain ⟨hc,n,s,hs,hg,h⟩ := hh
  obtain ⟨i,hi⟩ := hg (f (genericPoint Y.S))
  obtain ⟨U,hu,ha,he,hR⟩ := h i
  have hu' : f (genericPoint Y.S) ∈ U := (he _).mpr hi
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨_,hu'⟩⟩
  let t := (s i)⁻¹
  have ht : LocalEquation H (f (genericPoint Y.S)) t := inverseFrame hi
  obtain ⟨G,hG⟩ := InFrame.exists hx hc ht
  have hgen {z} (hz : z ∈ images f hk hx ht 1) : IsSection G ⊤ 1 z :=
    section_span_mem hy G z (images_section hG hz)
  refine ⟨G,hG.restrict,fun y => ?_,fun a ha' => ?_⟩
  · obtain ⟨z,hz,hz'⟩ := images_generated (hk := hk) (hx := hx) (ht := ht) hG hA y
    exact ⟨z,hgen hz,hz'⟩
  by_contra! hneg
  let F := algebraicClosure V.F Y.F
  have hone : IsSection G ⊤ 1 1 :=
    hgen (mem_images.mpr ⟨s i,(hs i).2,1,by rw [map_one,pow_one,inv_mul_cancel₀ hi.1],map_one _⟩)
  have halg {z} (hz : IsSection G ⊤ 1 z) : z ∈ F := by
    have hl : z/a ∈ F := mem_algebraicClosure_iff.mpr (hneg z hz)
    have hr : 1/a ∈ F := mem_algebraicClosure_iff.mpr (hneg 1 hone)
    simpa [div_mul_cancel₀ _ ha'] using div_mem hl hr
  have hfirst (z : X.F) (hz : z ∈ Algebra.adjoin k (Set.range fun j => s j/s i)) :
      ∃ b, RestrictsFunction f z b ∧ b ∈ F := by
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      have hj : IsSection (1 • H) ⊤ 1 (s j) := by simpa using (hs j).2
      let w : sectionSpace hx ((1:ℕ) • H) := ⟨s j,hj⟩
      have hb := (sliceMap hx hk ht 1).choose_spec w
      refine ⟨_,?_,halg (hgen (mem_images.mpr ⟨s j,(hs j).2,hb⟩))⟩
      simpa only [w,t,pow_one,div_eq_mul_inv,mul_comm] using hb
    | algebraMap c =>
      refine ⟨_,scalarPullback hk c,?_⟩
      rw [IsScalarTower.algebraMap_apply k V.F Y.F]
      exact F.algebraMap_mem _
    | add z w _ _ h₁ h₂ =>
      obtain ⟨b,⟨u,hu,hu'⟩,hb⟩ := h₁
      obtain ⟨c,⟨v,hv,hv'⟩,hc⟩ := h₂
      exact ⟨b+c,⟨u+v,by rw [map_add,hu,hv],by erw [map_add,hu',hv']⟩,F.add_mem hb hc⟩
    | mul z w _ _ h₁ h₂ =>
      obtain ⟨b,hu,hb⟩ := h₁
      obtain ⟨c,hv,hc⟩ := h₂
      exact ⟨b*c,restrict_mul hu hv,F.mul_mem hb hc⟩
  have hsecond (w : Γ(X.S,U)) :
      Y.S.germToFunctionField (f ⁻¹ᵁ U) (f.app U w) ∈ F := by
    obtain ⟨b,hb,hm⟩ := hfirst _ (hR.le (Set.mem_range_self w))
    have hl : RestrictsFunction f (X.S.germToFunctionField U w)
        (Y.S.germToFunctionField (f ⁻¹ᵁ U) (f.app U w)) :=
      ⟨_,X.S.algebraMap_germ_eq_germToFunctionField hu' w,
        f.germ_stalkMap_apply U (genericPoint Y.S) hu' w⟩
    rwa [restrict_unique hl hb]
  have hthird := finiteAlgebraic (f.app U).hom (Y.S.germToFunctionField (f ⁻¹ᵁ U)).hom
    (f.finite_app U ha) (K := V.F) hsecond
  exact hd.ne' (trdeg_eq_zero_iff.mpr (chartAlgebraic (V := V) _ (ha.preimage f) hthird))

end BCHM.NV.Increment.Pencil
end

/-! Choose a horizontal member of a pencil, still avoiding finitely many
prescribed points. The only requirement on the ground field is infinitude.
The vanishing subspaces use the frame construction of DilutionChoice. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre Flatten
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X V : Variety k} {g : X.S ⟶ V.S} {D : Divisor X}
def vanish (x : X.S) (t : X.F) : Submodule k X.F where
  carrier := {s | ∃ a : X.S.presheaf.stalk x, a ∈ IsLocalRing.maximalIdeal _ ∧
    algebraMap (X.S.presheaf.stalk x) X.S.functionField a = t*s}
  zero_mem' := ⟨0,zero_mem _,by simp⟩
  add_mem' := by
    rintro s r ⟨a,ha,h⟩ ⟨b,hb,h'⟩
    exact ⟨a+b,add_mem ha hb,by rw [map_add,h,h',mul_add]⟩
  smul_mem' := by
    rintro c s ⟨a,ha,h⟩
    let e := (Scheme.ΓSpecIso (.of k)).inv
    let b := X.S.presheaf.germ ⊤ x (Opens.mem_top _) (X.toSpec.appTop (e c))
    have he : algebraMap (X.S.presheaf.stalk x) X.S.functionField b =
        algebraMap k X.F c := X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _
    exact ⟨b*a,Ideal.mul_mem_left _ _ ha,by rw [map_mul,he,h,Algebra.smul_def,mul_left_comm]⟩

theorem unitOfGeneration {D : Divisor X} {s t : X.F} {x : X.S}
    (hx : IsNormal X.S) (ht : LocalEquation D x t) (hs : GeneratesAt D 1 s x) :
    s ∉ vanish x t := by
  obtain ⟨V,hv,ht0,he⟩ := ht
  obtain ⟨hs0,U,hu,hh⟩ := hs
  obtain ⟨a,ha,ha'⟩ := Session1.germ_unit_of_order_zero hx (V := V ⊓ U)
    (x := x) ⟨hv,hu⟩ (t*s) (mul_ne_zero ht0 hs0) (fun P hp => by
      have h := hh P hp.2
      rw [Nat.cast_one, one_mul,he P hp.1,add_comm] at h
      rw [ord,Scheme.ord_mul ht0 hs0]
      exact_mod_cast h)
  rintro ⟨b,hb,hb'⟩
  have h : b = a := IsFractionRing.injective _ X.S.functionField (hb'.trans ha'.symm)
  exact hb (h.symm ▸ ha)

lemma chooseOutside [Infinite k] (hx : IsNormal X.S) {t : X.S → X.F}
    (ht : ∀ x, LocalEquation D x (t x)) (S : Finset X.S)
    (hg : ∀ x ∈ S, ∃ s, IsSection D ⊤ 1 s ∧ GeneratesAt D 1 s x)
    (B : Submodule k X.F) (hb : ∃ s, IsSection D ⊤ 1 s ∧ s ∉ B) :
    ∃ s, IsSection D ⊤ 1 s ∧ s ∉ B ∧ ∀ x ∈ S, s ∉ vanish x (t x) := by
  let L := sectionSpace hx D
  let G : Option S → Submodule k L
    | none => B.comap L.subtype
    | some x => (vanish x.val (t x.val)).comap L.subtype
  have hG (x : Option S) : G x ≠ ⊤ := by
    intro h
    cases x with
    | none =>
      obtain ⟨s,hs,hb⟩ := hb
      exact hb (show (⟨s,hs⟩ : L) ∈ G none by rw [h]; trivial)
    | some x =>
      obtain ⟨s,hv,hgen⟩ := hg x.val x.property
      exact unitOfGeneration hx (ht _) hgen
        (show (⟨s,hv⟩ : L) ∈ G (some x) by rw [h]; trivial)
  obtain ⟨s,hs'⟩ := Submodule.exists_forall_notMem_of_forall_ne_top G hG
  exact ⟨s.val,s.property,hs' none,fun x h => hs' (some ⟨x,h⟩)⟩

lemma avoids {x : X.S} {t s : X.F} (hx : IsNormal X.S) (ht : LocalEquation D x t)
    (hs : IsSection D ⊤ 1 s) (h₀ : s ≠ 0) (hh : s ∉ vanish x t)
    {A : Divisor X} (hA : Principal A s) : x ∉ support (A+D) := by
  obtain ⟨U,hu,ht0,he⟩ := ht
  obtain ⟨a,ha⟩ := Session1.germ_of_order_nonneg hx hu (t * s) (fun P hp => by
    have h := (unroundedSectionTest D ⊤ 1 _ h₀).mp hs P trivial
    rw [Nat.cast_one,one_mul,he P hp,add_comm] at h
    rw [ord,Scheme.ord_mul ht0 h₀]
    exact_mod_cast h)
  have ha' : IsUnit a := by
    by_contra hua
    exact hh ⟨a,hua,ha⟩
  intro hm
  obtain ⟨P,hP,hP'⟩ := Set.mem_iUnion₂.mp hm
  have hp : P.val ⤳ x := specializes_iff_mem_closure.mpr hP'
  have hpu := ha'.map (X.S.presheaf.stalkSpecializes hp).hom
  have h0 := Scheme.ord_algebraMap_eq_zero_of_isUnit (X := X.S) (x := P.val) hpu
  have heq : algebraMap (X.S.presheaf.stalk P.val) X.S.functionField
      (X.S.presheaf.stalkSpecializes hp a) = t * s :=
    (congrArg (fun g => (g : X.S.presheaf.stalk x ⟶ X.S.functionField) a)
      (X.S.presheaf.stalkSpecializes_comp (genericPoint_specializes P.val) hp)).trans ha
  change Scheme.ord (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField
    (X.S.presheaf.stalkSpecializes hp a)) P.val = 0 at h0
  rw [heq,Scheme.ord_mul ht0 h₀,add_comm] at h0
  apply Finsupp.mem_support_iff.mp hP
  rw [Finsupp.add_apply,hA.2,he P (hp.mem_open U.isOpen hu),← Int.cast_add]
  exact_mod_cast h0

def algebraicRatio (V : Variety k) [Algebra V.F X.F] [IsScalarTower k V.F X.F]
    (t : X.F) : Submodule k X.F where
  carrier := {s | s/t ∈ algebraicClosure V.F X.F}
  zero_mem' := by simp
  add_mem' := fun {s r} hs hr => by
    change (s+r)/t ∈ algebraicClosure V.F X.F
    rw [add_div]
    exact add_mem hs hr
  smul_mem' := fun a s hs => by
    change (a • s)/t ∈ algebraicClosure V.F X.F
    rw [Algebra.smul_def,mul_div_assoc,IsScalarTower.algebraMap_apply k V.F X.F]
    exact mul_mem ((algebraicClosure V.F X.F).algebraMap_mem _) hs

lemma pencilAvoid (T : Submodule k X.F) {s t : X.F} (h : t ∉ T ∨ s ∉ T) :
    ∀ᶠ a : k in cofinite, s + a • t ∉ T := by
  apply eventually_cofinite.mpr
  apply Set.Subsingleton.finite
  intro a ha b hb
  have h₁ : s + a • t ∈ T := not_not.mp ha
  have h₂ : s + b • t ∈ T := not_not.mp hb
  by_contra hne
  have h₃ : (a-b) • t ∈ T := by
    rw [sub_smul]
    simpa using T.sub_mem h₁ h₂
  have h₄ : t ∈ T := by simpa [smul_smul,sub_ne_zero.mpr hne] using T.smul_mem (a-b)⁻¹ h₃
  exact h.elim (fun e => e h₄) (fun e => e (by simpa using T.sub_mem h₁ (T.smul_mem a h₄)))

lemma specializesRatio {x : X.S} {z s t : X.F} {a : k} (hx : IsNormal X.S)
    (hk : g ≫ V.toSpec = X.toSpec) (hz : LocalEquation D x z)
    (ht : IsSection D ⊤ 1 t) (h₀ : t ≠ 0)
    (ht' : t ∉ vanish x z) (hs : s + a • t ∈ vanish x z) :
    SpecializesFrom g x (s/t) := by
  obtain ⟨u,hu⟩ := multiplyGerm hx (Opens.mem_top x) (m := 1) (t := z) (by simpa using hz) ht
  have hu' : IsUnit u := by_contra fun hn => ht' ⟨u,hn,hu⟩
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu'
  obtain ⟨w,hw,hw'⟩ := hs
  let b := X.S.presheaf.germ ⊤ x trivial (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv a))
  have hb : algebraMap (X.S.presheaf.stalk x) X.S.functionField b =
      algebraMap k X.F a := X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _
  letI := Flatten.residueScalar V (g x)
  letI := Flatten.residueScalar X x
  refine ⟨w*v-b,?_, -algebraMap k (V.S.residueField (g x)) a,?_⟩
  · let q := algebraMap (X.S.presheaf.stalk x) X.S.functionField
    have hv' : q v = (z*t)⁻¹ := by
      symm
      apply inv_eq_of_mul_eq_one_right
      rw [← hu,← map_mul,hv,map_one]
    rw [map_sub,map_mul,hw',hv',hb,Algebra.smul_def]
    obtain ⟨_,_,hz',_⟩ := hz
    field_simp
    ring
  have he : X.S.residue x w = 0 := (IsLocalRing.residue_eq_zero_iff w).mpr hw
  rw [map_neg,map_sub,map_mul,he,zero_mul,zero_sub,Flatten.residueComm hk x]
  rfl

lemma supportSelf {A : Divisor X} {P : Prime X} (hp : P ∈ A.support) :
    P.val ∈ support A := Set.mem_iUnion₂.mpr ⟨P,hp,subset_closure (Set.mem_singleton _)⟩

lemma nonvanishingOutside (hx : IsNormal X.S) {z t : X.F} {P : Prime X}
    (hz : LocalEquation D P.val z) {A : Divisor X} (ha : Principal A t)
    (hp : P ∉ (A+D).support) : t ∉ vanish P.val z := by
  have he := Finsupp.notMem_support_iff.mp hp
  rw [Finsupp.add_apply,ha.2] at he
  exact unitOfGeneration hx hz (Bounded.generatesAtPrime ha.1 (by simpa using he))


set_option maxHeartbeats 1200000 in
theorem generalMember [Infinite k] [Algebra V.F X.F] [IsScalarTower k V.F X.F]
    (hx : IsNormal X.S) (hc : Cartier D) (hfree : BaseFree D) (hv : Varies D V)
    (hk : g ≫ V.toSpec = X.toSpec)
    (horiz : ∀ u : X.F, ¬ IsAlgebraic V.F u →
      ∀ᶠ P : Prime X in cofinite, SpecializesFrom g P.val u → g P.val = genericPoint V.S)
    (S : Finset X.S) :
    ∃ A : Divisor X, 0 ≤ A ∧ (∃ s, Principal (A-D) s) ∧
        (∀ x ∈ S, x ∉ support A) ∧ ∀ P ∈ A.support, g P.val = genericPoint V.S := by
  choose z hz using frames_of_cartier hc
  obtain ⟨w,hw,hw',_⟩ := hfree (genericPoint X.S)
  obtain ⟨t,ht,ht₀,hta⟩ := chooseOutside hx hz S (fun x _ => hfree x) ⊥
    ⟨w,hw,by simpa using hw'⟩
  have h₀ : t ≠ 0 := by simpa using ht₀
  obtain ⟨T,hT,_⟩ := principalExists t h₀
  let F := (T+D).support.image Subtype.val
  obtain ⟨s,hs,hs₀,hsa⟩ := chooseOutside hx hz F (fun x _ => hfree x)
    (algebraicRatio V t) (by simpa [algebraicRatio,mem_algebraicClosure_iff] using hv t h₀)
  have hn : ¬ IsAlgebraic V.F (s/t) := fun h => hs₀ (mem_algebraicClosure_iff.mpr h)
  have hpair (P : Prime X) : t ∉ vanish P.val (z P.val) ∨ s ∉ vanish P.val (z P.val) := by
    by_cases h : P ∈ (T+D).support
    · exact .inr (hsa _ (Finset.mem_image_of_mem _ h))
    exact .inl (nonvanishingOutside hx (hz _) hT h)
  have hexc := eventually_cofinite.mp (horiz _ hn)
  obtain ⟨a,ha,hS,hE⟩ := ((pencilAvoid (⊥ : Submodule k X.F) (s := s) (Or.inl ht₀)).and
    ((S.finite_toSet.eventually_all.mpr fun x hx =>
      pencilAvoid (vanish x (z x)) (s := s) (.inl (hta x hx))).and
      (hexc.eventually_all.mpr fun P _ => pencilAvoid _ (hpair P)))).exists
  have hne : s + a • t ≠ 0 := by simpa using ha
  have hst : IsSection D ⊤ 1 (s+a • t) :=
    (sectionSpace hx D).add_mem hs ((sectionSpace hx D).smul_mem a ht)
  obtain ⟨A,hA,_⟩ := principalExists _ hne
  refine ⟨A+D,?_,⟨_,by rw [add_sub_cancel_right];exact hA⟩,
    fun x hx' => avoids hx (hz _) hst hne (hS x hx') hA,?_⟩
  · intro P
    simpa [hA.2] using (unroundedSectionTest _ _ _ _ hne).mp hst P trivial
  intro P hP
  have hm : s+a • t ∈ vanish P.val (z P.val) :=
    by_contra fun hh => avoids hx (hz _) hst hne hh hA (supportSelf hP)
  have ht' : t ∉ vanish P.val (z P.val) := by
    intro hh
    exact (hpair P).resolve_left (not_not.mpr hh)
      (by simpa using (vanish P.val (z P.val)).sub_mem hm ((vanish P.val (z P.val)).smul_mem a hh))
  have hf : SpecializesFrom g P.val (s/t) → g P.val = genericPoint V.S :=
    by_contra fun he => hE P he hm
  exact hf (specializesRatio hx hk (hz _) ht h₀ ht' hm)

end BCHM.NV.Increment.Pencil
end

/-! Avoid the codimension-two components of the base locus. On each
normalized component cut out by the resulting hyperplane, the induced
linear system is still generated at every codimension-one point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Pencil
open Session1 BB GeneralFibre Flatten
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y V : Variety k} {n : ℕ} {D H : Divisor X}

def Moving (D : Divisor X) : Prop :=
  Cartier D ∧ ∀ P : Prime X, ∃ s, IsSection D ⊤ 1 s ∧ GeneratesAt D 1 s P.val

lemma atGeneric (hd : Moving D) :
    ∃ s, IsSection D ⊤ 1 s ∧ GeneratesAt D 1 s (genericPoint X.S) := by
  by_cases h : D = 0
  · subst D
    exact ⟨1,Or.inr (by simp [ord]),one_ne_zero,⊤,trivial,by simp [ord]⟩
  obtain ⟨P,hP⟩ := Finsupp.support_nonempty_iff.mpr h
  obtain ⟨s,hs,h₀,U,hu,h⟩ := hd.2 P
  exact ⟨s,hs,h₀,U,(genericPoint_specializes _).mem_open U.isOpen hu,h⟩

lemma genericComponents {Z : Set X.S} (h : IsClosed Z) :
    ∃ S : Finset X.S, ∀ x ∈ Z, ∃ y ∈ S, y ∈ Z ∧ y ⤳ x := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have : QuasiSober Z := h.isClosedEmbedding_subtypeVal.quasiSober
  have : Finite (irreducibleComponents Z) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let F (C : irreducibleComponents Z) := (genericPoints.ofComponent C).val.val
  refine ⟨(Set.finite_range F).toFinset,fun x hx => ?_⟩
  let w : Z := ⟨x,hx⟩
  let C : irreducibleComponents Z :=
    ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
  let t := (genericPoints.ofComponent C).val
  have ht : t ⤳ w := (genericPoints.isGenericPoint_ofComponent C).specializes
    mem_irreducibleComponent
  exact ⟨_,(Set.finite_range F).mem_toFinset.mpr (Set.mem_range_self C),
    t.property,ht.map continuous_subtypeVal⟩

lemma baseLocus (hd : Moving D) :
    ∃ S : Finset X.S, ∀ x : X.S, Order.coheight x ≤ 2 → x ∉ S →
      ∃ s, IsSection D ⊤ 1 s ∧ GeneratesAt D 1 s x := by
  let Z : Set X.S := {x | ¬ ∃ s, IsSection D ⊤ 1 s ∧ GeneratesAt D 1 s x}
  have hZ : IsClosed Z := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨s,hs,h₀,U,hu,h⟩ := not_not.mp (show x ∉ Z from hx)
    exact ⟨U,fun y hy hn => hn ⟨s,hs,h₀,U,hy,h⟩,U.isOpen,hu⟩
  obtain ⟨S,hS⟩ := genericComponents hZ
  refine ⟨S,fun x hx hs => by_contra fun hn => ?_⟩
  obtain ⟨y,hy,hy',hxy⟩ := hS x hn
  have hlt : x < y := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hxy) fun hle =>
    hs ((hxy.antisymm (Scheme.le_iff_specializes.mp hle)).eq ▸ hy)
  have hle : Order.coheight y ≤ 1 :=
    (ENat.add_le_add_iff_right (by decide : (1:ℕ∞) ≠ ⊤)).mp
      ((Order.coheight_add_one_le hlt).trans hx)
  by_cases h : Order.coheight y = 0
  · have hg := genericPoint_specializes y
    have he := ((Scheme.le_iff_specializes.mp (Order.coheight_eq_zero.mp h
      (Scheme.le_iff_specializes.mpr hg))).antisymm hg).eq
    exact hy' (he.symm ▸ atGeneric hd)
  exact hy' (hd.2 ⟨y,le_antisymm hle (Order.one_le_iff_ne_zero.mpr h)⟩)

lemma sliceCoheight {P : Prime X} (M : Slice P n)
    (hd : topologicalKrullDim X.S = (n+1:ℕ)) (Q : Prime M.Y) :
    Order.coheight (M.f Q.val) ≤ 2 := by
  have := M.finite
  let y := M.f Q.val
  have hsub : closure ({Q.val} : Set M.Y.S) ⊆ M.f ⁻¹' closure ({y} : Set X.S) :=
    closure_minimal (Set.singleton_subset_iff.mpr (subset_closure (Set.mem_singleton y)))
      (isClosed_closure.preimage M.f.continuous)
  have hle := (topologicalKrullDim_le_of_subset hsub).trans
    (finitePreimage isClosed_closure)
  by_contra! hn
  have h₃ : (2:ℕ∞) + 1 ≤ Order.coheight y :=
    (ENat.add_one_le_iff (by decide : (2:ℕ∞) ≠ ⊤)).mpr hn
  have hbad : ((n:WithBot ℕ∞) + 1) + 1 ≤ topologicalKrullDim X.S := by
    rw [← M.form.dimension,GeneralFibre.codim Q.val,Q.property,GeneralFibre.codim y]
    simp only [WithBot.coe_one,add_assoc]
    refine add_le_add hle ?_
    norm_num
    exact WithBot.coe_le_coe.mpr h₃
  rw [hd] at hbad
  exact Nat.not_succ_le_self (n+1) (by exact_mod_cast hbad)

lemma movingSlice (hx : IsNormal X.S) (hd : Moving D)
    (hdim : topologicalKrullDim X.S = (n+1:ℕ)) (M : ∀ P : Prime X, Slice P n) :
    ∃ (S : Finset X.S) (E : ∀ P, Divisor (M P).Y),
      (∀ P, RestrictsCartier (M P).f D (E P)) ∧
      ∀ (A : Divisor X), (∀ x ∈ S, x ∉ support A) →
        ∀ P ∈ A.support, Moving (E P) := by
  obtain ⟨S,hS⟩ := baseLocus hd
  choose t ht using fun P => frames_of_cartier hd.1 ((M P).f (genericPoint (M P).Y.S))
  choose E hE using fun P => InFrame.exists (f := (M P).f) hx hd.1 (ht P)
  refine ⟨S,E,fun P => (hE P).restrict,fun A ha P hp => ⟨(hE P).2.1,fun Q => ?_⟩⟩
  have hq : (M P).f Q.val ∉ S := by
    intro hh
    apply ha _ hh
    have hv := (genericPoint_specializes Q.val).map (M P).f.continuous
    rw [(M P).generic] at hv
    exact Set.mem_iUnion₂.mpr ⟨P,hp,specializes_iff_mem_closure.mp hv⟩
  obtain ⟨s,hs,hg⟩ := hS _ (sliceCoheight (M P) hdim Q) hq
  obtain ⟨z,hz,_,hg⟩ := images_generator (hk := (M P).hk) (hx := hx) (ht := ht P)
    (hE P) hs Q.val hg
  exact ⟨z,section_span_mem (M P).normal _ _ (images_section (hE P) hz),hg⟩

end BCHM.NV.Increment.Pencil
end
