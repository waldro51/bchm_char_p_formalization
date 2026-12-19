module

public import BCHM.Session5.DesEvaluation
import BCHM.Session5.MovClosed
import BCHM.Session1.AmpleTwist
import BCHM.Session1.FrameRelations
import BCHM.Session5.InFrame
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.ProperFibreDimensionNeighbourhood.Basic
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import Mathlib.Tactic.Linarith

/-! A proper dominant map has the expected fibre dimension away from
a closed subset of codimension at least two. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil
variable {k : Type u} [Field k] {X W : Variety k} {r : ℕ} {g : W.S ⟶ X.S}

lemma splitDim (x : X.S) :
    ∃ a b : ℕ, topologicalKrullDim X.S = ↑(a+b) ∧
      topologicalKrullDim (closure ({x} : Set X.S)) = a ∧ Order.coheight x = b := by
  obtain ⟨Y,j,_,hj,he⟩ := pointClosure x
  have hh := (j.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq
  obtain ⟨a,ha⟩ : ∃ n : ℕ, topologicalKrullDim (closure ({x} : Set X.S)) = n :=
    ⟨_,hh.symm.trans (dimensionNat Y)⟩
  have hn : Order.coheight x ≠ ⊤ := by
    intro h
    have hg := codim x
    rw [ha,h,dimensionNat X] at hg
    generalize ((topologicalKrullDim X.S).unbotD 0).toNat = n at hg
    simp [← ENat.WithBot.coe_eq_natCast,← WithBot.coe_add] at hg
  refine ⟨a,_,?_,ha,(ENat.coe_toNat hn).symm⟩
  rw [codim x,ha,← ENat.coe_toNat hn,Nat.cast_add,ENat.WithBot.coe_eq_natCast,ENat.toNat_coe]

lemma smallFibre (hk : g ≫ X.toSpec = W.toSpec)
    (he : g (genericPoint W.S) = genericPoint X.S)
    (hd : topologicalKrullDim W.S = topologicalKrullDim X.S + r)
    (x : X.S) (hx : Order.coheight x ≤ 1) :
    topologicalKrullDim (g.fiber x) ≤ r := by
  obtain ⟨a,b,hX,ha,hb⟩ := splitDim x
  let i := g.fiberι x
  have hi (y : g.fiber x) : g (i y) = x := by
    exact (g.range_fiberι x).le (Set.mem_range_self _)
  have hle (y : g.fiber x) : Order.coheight (i y) ≤ (b+r : ℕ) := by
    obtain ⟨c,d,hW,hc,hd'⟩ := splitDim (i y)
    have hl := imageLower hk (i y)
    rw [hi,ha,hc] at hl
    have hl' : a ≤ c := by exact_mod_cast hl
    rw [hX,hW] at hd
    have hh : c+d = a+b+r := by exact_mod_cast hd
    rw [hd']
    exact_mod_cast (show d ≤ b+r by omega)
  have hge (y : g.fiber x) : (b : ℕ∞) ≤ Order.coheight (i y) := by
    by_cases hy : i y = genericPoint W.S
    · have hz : x = genericPoint X.S := (hi y).symm.trans ((congrArg g hy).trans he)
      have h₀ : Order.coheight x = 0 := by
        rw [hz]
        exact Order.coheight_eq_zero.mpr (show IsMax (genericPoint X.S) from fun z _ =>
          Scheme.le_iff_specializes.mpr (genericPoint_specializes z))
      rw [← hb,h₀]
      exact bot_le
    exact hb ▸ hx.trans (nonzeroCoheight hy)
  have hm : StrictMono i := by
    intro y z hy
    refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr
      ((Scheme.le_iff_specializes.mp hy.le).map i.continuous),fun e => hy.not_ge ?_⟩
    exact Scheme.le_iff_specializes.mpr
      ((i.isEmbedding.toIsInducing.specializes_iff).mp (Scheme.le_iff_specializes.mp e))
  have hlen (p : LTSeries (g.fiber x)) : (b : ℕ∞) + p.length ≤ Order.coheight (i p.head) := by
    induction p using RelSeries.inductionOn with
    | singleton y => simpa using hge y
    | cons p y hy ih =>
      rw [RelSeries.head_cons,RelSeries.cons_length,Nat.cast_add,Nat.cast_one,← add_assoc]
      exact (add_le_add_left ih _).trans (Order.coheight_add_one_le (hm hy))
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun T => ?_
  let e := irreducibleSetEquivPoints (α := g.fiber x)
  rw [← Order.coheight_orderIso e T,← ENat.WithBot.coe_eq_natCast,WithBot.coe_le_coe]
  apply Order.coheight_le
  intro p _
  have hh : b + p.length ≤ b+r := by exact_mod_cast (hlen p).trans (hle p.head)
  exact_mod_cast Nat.le_of_add_le_add_left hh

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil
variable {k : Type u} [Field k] {X W : Variety k} {r : ℕ} {g : W.S ⟶ X.S}

lemma relativeClosure (hk : g ≫ X.toSpec = W.toSpec) (w : W.S) :
    topologicalKrullDim (closure ({w} : Set W.S)) ≤ topologicalKrullDim (g.fiber (g w)) +
      topologicalKrullDim (closure ({g w} : Set X.S)) := by
  obtain ⟨Y,i,hi,hic,ie⟩ := pointClosure w
  obtain ⟨V,j,hj,hjc,je⟩ := pointClosure (g w)
  have hrg : Set.range (i ≫ g) ⊆ Set.range j := by
    rintro _ ⟨u,rfl⟩
    exact je.ge (specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr (ie.le (Set.mem_range_self u))).map g.continuous))
  obtain ⟨p,hp⟩ := closedFactor j hrg
  obtain ⟨y,hy⟩ := ie.ge (subset_closure (Set.mem_singleton _))
  have hk' : p ≫ V.toSpec = Y.toSpec := by
    rw [← hj.2,← Category.assoc,hp,Category.assoc,hk,hi.2]
  have h := fibreLower p hk' y
  rw [(i.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ie)).isHomeomorph.topologicalKrullDim_eq,
    (j.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr je)).isHomeomorph.topologicalKrullDim_eq] at h
  refine h.trans (add_le_add ?_ le_rfl)
  rw [(i.isEmbedding.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq,
    (g.fiberHomeo (g w)).isHomeomorph.topologicalKrullDim_eq]
  apply topologicalKrullDim_le_of_subset
  rintro _ ⟨u,hu,rfl⟩
  change p u = p y at hu
  change (i ≫ g) u = g w
  rw [← hp,Scheme.Hom.comp_apply,hu,← Scheme.Hom.comp_apply,hp,Scheme.Hom.comp_apply,hy]

theorem wideDimension (hp : ProjectiveOver g) (hs : Function.Surjective g)
    (hd : topologicalKrullDim W.S = topologicalKrullDim X.S + r) :
    ∃ O : X.S.Opens, Wide O ∧ ∀ w : W.S, g w ∈ O → Order.coheight (g w) ≤ Order.coheight w := by
  have := isProper_of_isProjectiveMorphism _ hp.1
  have : Surjective g := ⟨hs⟩
  let S := {x : X.S | topologicalKrullDim (g.fiber x) ≤ r}
  have hS : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨O,ho,_,_,_,_,_,hO⟩ :=
      Stacks.AlgebraicGeometry.ProperFibreDimension.exists_affineOpen_fiberDimension_le g x r hx
    exact ⟨O,fun y hy => hO y hy,O.isOpen,ho⟩
  refine ⟨⟨_,hS⟩,smallFibre hp.2 (map_genericPoint_of_isDominant g) hd,fun w hw => ?_⟩
  obtain ⟨a,b,hX,ha,hb⟩ := splitDim (g w)
  obtain ⟨c,d,hW,hc,hd'⟩ := splitDim w
  have hle := (relativeClosure hp.2 w).trans (add_le_add
    (show topologicalKrullDim (g.fiber (g w)) ≤ r from hw) le_rfl)
  rw [hc,ha] at hle
  rw [hX,hW] at hd
  have h₁ : c ≤ r+a := by exact_mod_cast hle
  have h₂ : c+d = a+b+r := by exact_mod_cast hd
  rw [hb,hd']
  exact_mod_cast (show b ≤ d by omega)

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X W : Variety k} {D H A : Divisor X}

lemma avoidsGenerate (hx : IsNormal X.S) {s t : X.F} {x : X.S}
    (ht : LocalEquation D x t) (hs : IsSection D ⊤ 1 s) (h₀ : s ≠ 0)
    (hh : s ∉ vanish x t) : GeneratesAt D 1 s x := by
  obtain ⟨A,ha,_⟩ := principalExists s h₀
  have hc : IsClosed (support (A+D)) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨h₀,⟨_,hc.isOpen_compl⟩,Pencil.avoids hx ht hs h₀ hh ha,fun P hp => ?_⟩
  have h : P ∉ (A+D).support := fun h => hp (supportSelf h)
  simpa [ha.2] using Finsupp.notMem_support_iff.mp h

lemma preservesFree {s : X.F} (ha : Principal A s) (hc : Cartier A) (h : FreeDiv D) :
    FreeDiv (A+D) := by
  refine ⟨cartier_add hc h.1,fun x => ?_⟩
  obtain ⟨t,ht,ht₀,V,hv,he⟩ := h.2 x
  have hn := mul_ne_zero (inv_ne_zero ha.1) ht₀
  have heq (P : Prime X) :
      (ord P (s⁻¹ * t) : ℝ) + ↑(1:ℕ)*(A+D) P = (ord P t : ℝ) + ↑(1:ℕ)*D P := by
    rw [Finsupp.add_apply,ha.2,ord,Scheme.ord_mul (inv_ne_zero ha.1) ht₀,Scheme.ord_inv]
    simp [ord]
    ring
  refine ⟨_,(unroundedSectionTest _ _ _ _ hn).mpr (fun P hp => ?_),hn,V,hv,fun P hp => ?_⟩
  · rw [heq]
    exact (unroundedSectionTest _ _ _ _ ht₀).mp ht P hp
  rw [heq,he P hp]

lemma nonvanishCut [Infinite k] (hx : IsNormal X.S) (hh : BB.AffineSystem H)
    (Z : Set X.S) (hz : IsClosed Z) (S : Finset X.S) (hs : S.Nonempty)
    (hS : ∀ x ∈ S, x ∉ Z) :
    ∃ m : ℕ, 0 < m ∧ ∃ D : Divisor X, FreeDiv D ∧ 0 ≤ D ∧ FieldTrivial (D-m • H) ∧
      Z ⊆ support D ∧ ∀ x ∈ S, x ∉ support D := by
  let O : X.S.Opens := ⟨_,hz.isOpen_compl⟩
  choose V hv hu he using fun y : S =>
    eventual_chart hx (restrict_zero (𝟙 X.S)).1 hh y.val (show y.val ∈ O from hS y.val y.property)
  obtain ⟨m,hm,hg⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (eventually_all.mpr he)).exists
  let D := m • H
  have hD := hh.power hm
  choose t ht using frames_of_cartier hD.1
  let L : Submodule k X.F := BB.sectionSpace hx D ⊓ ⨅ z : Z, vanish z.val (t z.val)
  let F : S → Submodule k L := fun y => (vanish y.val (t y.val)).comap L.subtype
  have hF (y : S) : F y ≠ ⊤ := by
    obtain ⟨s,hc⟩ := hg y
    rw [zero_add] at hc
    have hl : s ∈ L := by
      refine ⟨hc.2.1,(Submodule.mem_iInf _).mpr fun z => ?_⟩
      by_contra hn
      exact hu y ((hc.2.2.2 _).mpr (avoidsGenerate hx (ht _) hc.2.1 hc.1 hn)) z.property
    intro h
    exact unitOfGeneration hx (ht _) ((hc.2.2.2 _).mp (hv y))
      (show (⟨s,hl⟩ : L) ∈ F y by rw [h]; trivial)
  obtain ⟨s,hs'⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F hF
  have hs₀ : s.val ≠ 0 := by
    obtain ⟨y,hy⟩ := hs
    exact fun e => hs' ⟨y,hy⟩ (show s ∈ F ⟨y,hy⟩ from
      show s.val ∈ vanish y (t y) by rw [e];exact zero_mem _)
  have hsec : IsSection D ⊤ 1 s.val := s.property.1
  obtain ⟨A,ha,_⟩ := principalExists s.val hs₀
  have ca : Cartier A := fun _ => ⟨⊤,s.val,trivial,hs₀,fun P _ => ha.2 P⟩
  have hD' : FreeDiv D := by
    refine ⟨hD.1,fun x => ?_⟩
    obtain ⟨v,_,hx,hv,hs,_,he⟩ := hD.2 x
    exact ⟨v,hs,(he x).mp hx⟩
  refine ⟨m,hm,A+D,preservesFree ha ca hD',fun P => ?_,?_,fun z hz => ?_,fun x h =>
    Pencil.avoids hx (ht x) hsec hs₀ (hs' ⟨x,h⟩) ha⟩
  · simpa [ha.2] using (unroundedSectionTest _ _ _ _ hs₀).mp hsec P trivial
  · simpa [D] using principalZero ha
  by_contra hn
  have hc : IsClosed (support (A+D)) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine unitOfGeneration hx (ht z) ?_ ((Submodule.mem_iInf _).mp s.property.2 ⟨z,hz⟩)
  refine ⟨hs₀,⟨_,hc.isOpen_compl⟩,hn,fun P hp => ?_⟩
  have h : P ∉ (A+D).support := fun h => hp (supportSelf h)
  simpa [ha.2,D] using Finsupp.notMem_support_iff.mp h

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open GeneralFibre Pencil Session1
variable {k : Type u} [Field k] {X W : Variety k} {D : Divisor X}
    {g : W.S ⟶ X.S} {x : X.S} {t : X.F}

lemma generatesOne (hn : x ∉ support D) : GeneratesAt D 1 1 x := by
  have hc : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨one_ne_zero,⟨_,hc.isOpen_compl⟩,hn,fun P hp => ?_⟩
  have h : P ∉ D.support := fun h => hp (supportSelf h)
  simp [ord,Finsupp.notMem_support_iff.mp h]

lemma unitAt (hx : IsNormal X.S) (h : IsSection D ⊤ 1 1)
    (ht : LocalEquation D x t) (a : X.S.presheaf.stalk x)
    (ha : algebraMap (X.S.presheaf.stalk x) X.S.functionField a = t) :
    x ∉ support D ↔ IsUnit a := by
  refine ⟨fun hn => by_contra fun hu =>
    unitOfGeneration hx ht (generatesOne hn) ⟨a,hu,by rwa [mul_one]⟩,fun hu => ?_⟩
  have hp : Principal (0 : Divisor X) 1 := ⟨one_ne_zero,fun _ => by simp [ord]⟩
  rw [← zero_add D]
  refine Pencil.avoids hx ht h one_ne_zero ?_ hp
  rintro ⟨b,hb,he⟩
  rw [mul_one,← ha] at he
  exact hb ((IsFractionRing.injective _ X.S.functionField he).symm ▸ hu)

lemma pullCut (hx : IsNormal X.S) (hw : IsNormal W.S) (hd : Cartier D) (h : 0 ≤ D)
    (he : g (genericPoint W.S) ∉ support D) :
    ∃ E, RestrictsCartier g D E ∧ 0 ≤ E ∧ support E = g ⁻¹' support D := by
  have hs : IsSection D ⊤ 1 1 :=
    (unroundedSectionTest _ _ _ _ one_ne_zero).mpr fun P _ => by simpa [ord] using h P
  have ht := inverseFrame (generatesOne he)
  obtain ⟨E,hE⟩ := InFrame.exists (f := g) hx hd ht
  have hn := hE.actual hx (fun _ => trivial) hs one_ne_zero
  refine ⟨E,hE.restrict,hn,?_⟩
  have hs' : IsSection E ⊤ 1 1 :=
    (unroundedSectionTest _ _ _ _ one_ne_zero).mpr fun P _ => by simpa [ord] using hn P
  ext x
  obtain ⟨V,a,hv,ha⟩ := hd (g x)
  have hη : g (genericPoint W.S) ∈ V :=
    ((genericPoint_specializes x).map g.continuous).mem_open V.isOpen hv
  obtain ⟨b,hb,hb'⟩ := restrict_ratio hx ⟨V,hη,ha⟩ ht
  have ha' : LocalEquation D (g x) a := ⟨V,hv,ha⟩
  have he' := hE.order hx ha' hb hb'
  obtain ⟨w,hw'⟩ := multiplyGerm hx (Opens.mem_top (g x)) (m := 1) (t := a)
    (by simpa using ha') hs
  rw [mul_one] at hw'
  have hm : algebraMap (W.S.presheaf.stalk x) W.S.functionField (g.stalkMap x w) = b := by
    apply restrict_unique _ hb
    rw [inv_one,div_one,← hw']
    exact restrict_germ g x w
  exact not_iff_not.mp ((unitAt hw hs' he' _ hm).trans
    ((isUnit_map_iff (g.stalkMap x).hom w).trans (unitAt hx hs ha' _ hw').symm))

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
variable {k : Type u} [Field k] {X W : Variety k} {H : Divisor X}
    {g : W.S ⟶ X.S} {T Z : Set X.S} {i m : ℕ}

def Bound (g : W.S ⟶ X.S) (T : Set X.S) (i : ℕ) : Prop :=
  ∀ w : W.S, g w ∈ T → (i : ℕ∞) ≤ Order.coheight w

lemma thin (hc : IsClosed T) (hb : Bound g T i)
    (hz : ∀ w, g w ∈ T → g w ∈ Z → (i : ℕ∞) < Order.coheight w) :
    ∃ S : Set X.S, S.Finite ∧ S ⊆ Zᶜ ∧ ∀ w, g w ∈ T → g w ∉ S → (↑(i+1:ℕ) : ℕ∞) ≤ Order.coheight w := by
  have := W.compact
  have : AlgebraicGeometry.IsNoetherian W.S := {}
  obtain ⟨F,hF,hc',hi,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (hc.preimage g.continuous)
  have : Finite F := hF.to_subtype
  choose z hz' using fun i : F => QuasiSober.sober (hi i.val i.property) (hc' i.val i.property)
  let S := (Set.range (g ∘ z)) ∩ Zᶜ
  refine ⟨S,(Set.finite_range _).subset Set.inter_subset_left,Set.inter_subset_right,
    fun w hw h => ?_⟩
  rw [Nat.cast_add,Nat.cast_one]
  apply (ENat.add_one_le_iff (by simp : (i : ℕ∞) ≠ ⊤)).mpr
  by_contra! hn
  obtain ⟨A,hA,hw'⟩ := Set.mem_sUnion.mp (he.le hw)
  let j : F := ⟨A,hA⟩
  have hs := (hz' j).specializes hw'
  have heq : g (z j) = g w := by
    by_cases h₁ : w ⤳ z j
    · exact congrArg g (hs.antisymm h₁).eq
    have hlt : w < z j := lt_iff_le_not_ge.mpr ⟨hs,h₁⟩
    have hl : i < Order.coheight w :=
      lt_of_le_of_lt (hb _ (he.ge (Set.mem_sUnion.mpr ⟨A,hA,(hz' j).mem⟩)))
        (Order.coheight_strictAnti hlt (lt_of_le_of_lt (Order.coheight_anti hlt.le)
          (lt_of_le_of_lt hn (by simp))))
    exact (hl.not_ge hn).elim
  exact h ⟨⟨j,heq⟩,fun hZ => (hz w hw hZ).not_ge hn⟩

def ProperCuts (g : W.S ⟶ X.S) : {m : ℕ} → Set X.S → ℕ → (Fin m → Divisor X) → Prop
  | 0, _, _, _ => True
  | _+1, T, i, A =>
    (∀ w, g w ∈ T → Order.coheight w = i → g w ∉ support (A 0)) ∧
      ProperCuts g (T ∩ support (A 0)) (i+1) (Fin.tail A)

def Chosen (H D : Divisor X) : Prop :=
  Pencil.FreeDiv D ∧ 0 ≤ D ∧ ∃ m : ℕ, 0 < m ∧ FieldTrivial (D-m • H)

end BCHM.NV.Increment.Sweep
end


@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment.Sweep
open Pencil
variable {k : Type u} [Field k] {X W : Variety k} {H : Divisor X}
    {g : W.S ⟶ X.S} {T Z U B : Set X.S} {i m n : ℕ}

lemma oneStep (hb : Bound g T n) (hi : i < n) {w : W.S} (hw : g w ∈ T) :
    (i : ℕ∞) < Order.coheight w := lt_of_lt_of_le (by exact_mod_cast hi) (hb w hw)

set_option maxHeartbeats 1800000 in
theorem chooseCuts [Infinite k] (hx : IsNormal X.S) (hh : BB.AffineSystem H)
    (hu : IsClosed U) (hb : IsClosed B) (hz : IsClosed Z)
    (hz₀ : genericPoint X.S ∉ Z) (hzw : Bound g Z n) (hzx : Bound (𝟙 X.S) Z n)
    (hzu : Bound (𝟙 X.S) (Z ∩ U) (n+1)) (hzb : Bound (𝟙 X.S) (Z ∩ B) (n+2))
    (ht : IsClosed T) (hw : Bound g T i) (hv : Bound (𝟙 X.S) T i)
    (hU : Bound (𝟙 X.S) (T ∩ U) (i+1)) (hB : Bound (𝟙 X.S) (T ∩ B) (i+2))
    (he : i+m = n) :
    ∃ A : Fin m → Divisor X, (∀ j, Chosen H (A j) ∧ Z ⊆ support (A j)) ∧
      ProperCuts g T i A ∧ ∀ v ∈ T, (∀ j, v ∈ support (A j)) →
        (n : ℕ∞) ≤ Order.coheight v ∧
        (v ∈ U → ↑(n+1 : ℕ) ≤ Order.coheight v) ∧
        (v ∈ B → ↑(n+2 : ℕ) ≤ Order.coheight v) := by
  induction m generalizing i T with
  | zero =>
    rw [Nat.add_zero] at he
    subst i
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,trivial,fun v h _ => ⟨hv v h,
      fun h' => hU v ⟨h,h'⟩,fun h' => hB v ⟨h,h'⟩⟩⟩
  | succ m ih =>
    obtain ⟨S,hs,hS,hs'⟩ := thin (Z := Z) ht hw
      (fun w _ h => oneStep hzw (by omega) (w := w) h)
    obtain ⟨R,hr,hR,hr'⟩ := thin (Z := Z) ht hv
      (fun w _ h => oneStep hzx (by omega) (w := w) h)
    obtain ⟨Q,hq,hQ,hq'⟩ := thin (Z := Z) (ht.inter hu) hU
      (fun w h' h => oneStep hzu (by omega) (w := w) ⟨h,h'.2⟩)
    obtain ⟨F,hf,hF,hf'⟩ := thin (Z := Z) (ht.inter hb) hB
      (fun w h' h => oneStep hzb (by omega) (w := w) ⟨h,h'.2⟩)
    have hfin := (hs.union (hr.union (hq.union hf))).insert (genericPoint X.S)
    have hne : hfin.toFinset.Nonempty :=
      ⟨_,hfin.mem_toFinset.mpr (Set.mem_insert _ _)⟩
    have hZ : ∀ x ∈ hfin.toFinset, x ∉ Z := fun x h =>
      Set.insert_subset hz₀ (Set.union_subset hS (Set.union_subset hR
        (Set.union_subset hQ hF))) (hfin.mem_toFinset.mp h)
    obtain ⟨l,hl,D,hD,hD',he',hz',ha⟩ := nonvanishCut hx hh Z hz _ hne hZ
    have hav (v : X.S) (h : v ∈ support D) : v ∉ S ∪ R ∪ Q ∪ F := by
      intro h'
      refine ha _ (hfin.mem_toFinset.mpr (Or.inr ?_)) h
      rwa [Set.union_assoc,Set.union_assoc] at h'
    have hc : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
    have hw' : Bound g (T ∩ support D) (i+1) := fun w h =>
      hs' w h.1 (fun h' => hav _ h.2 (.inl (.inl (.inl h'))))
    have hv' : Bound (𝟙 X.S) (T ∩ support D) (i+1) := fun w h =>
      hr' w h.1 (fun h' => hav _ h.2 (.inl (.inl (.inr h'))))
    obtain ⟨A,hA,hp,ht'⟩ := ih (ht.inter hc) hw' hv'
      (fun w h => hq' w ⟨h.1.1,h.2⟩ (fun h' => hav _ h.1.2 (.inl (.inr h'))))
      (fun w h => hf' w ⟨h.1.1,h.2⟩ (fun h' => hav _ h.1.2 (.inr h')))
      (by omega)
    refine ⟨Fin.cons D A,?_,?_,fun v h h' => ht' v ⟨h,by simpa using h' 0⟩
      (fun j => by simpa using h' j.succ)⟩
    · simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
      exact ⟨⟨⟨hD,hD',l,hl,he'⟩,hz'⟩,hA⟩
    simp only [ProperCuts,Fin.cons_zero,Fin.tail_cons]
    refine ⟨fun w h h' h'' => ?_,hp⟩
    have hlt := hw' w ⟨h,h''⟩
    rw [h'] at hlt
    exact (Nat.not_succ_le_self i) (by exact_mod_cast hlt)

end BCHM.NV.Increment.Sweep
end

