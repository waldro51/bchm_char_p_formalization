module

public import BCHM.Session1.KleimanSheaf
public import BCHM.Session4.StageRestrict
public import StacksFrontier.AlgebraicGeometry.MayerVietorisHgroup.Classes
public import StacksFrontier.Topology.Sheaves.Cohomology.Locality.DegreeZeroSections
import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
import StacksFrontier.AlgebraicGeometry.RelativeAmpleAffineBase.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Abelian

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Cohomology.AmbientMayerVietoris Stacks.Ample Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Foundations.Rational Session1.Kleiman

set_option backward.isDefEq.respectTransparency false in
/-- For two open sets, splitting the mismatch of two local lifts only
requires ordinary first cohomology. Neither open has to be affine. -/
theorem splitOnCover {S : Scheme.{u}} (M : S.Modules)
    (h : IsZero (Hgroup S.ringCatSheaf ⊤ 1 M))
    (U V : S.Opens) (hc : U ⊔ V = ⊤) (s : Γ(M,U ⊓ V)) :
    ∃ (a : Γ(M,U)) (b : Γ(M,V)), M.presheaf.map (homOfLE inf_le_left).op a -
      M.presheaf.map (homOfLE inf_le_right).op b = s := by
  let R := S.ringCatSheaf
  obtain ⟨t,ht⟩ := (bijective_Hzero R (U ⊓ V) M).surjective s
  have hδ : (ambientDelta R ⊤ U V le_top le_top hc 0).app M = 0 := h.eq_of_tgt _ _
  obtain ⟨a,b,he⟩ := exists_restrict_sub_eq_of_ambientDelta_eq_zero R U V M ⊤
    le_top le_top hc 0 t (by rw [hδ]; rfl)
  refine ⟨(HzeroIso R U).hom.app M a,(HzeroIso R V).hom.app M b,?_⟩
  have he' := congrArg (ConcreteCategory.hom ((HzeroIso R (U ⊓ V)).hom.app M)) he
  rw [map_sub,Hzero_Hrestrict,Hzero_Hrestrict,ht] at he'
  exact he'

variable {k : Type u} [Field k] {Z B : Variety k} {π : Z.S ⟶ B.S}
    {D E : Divisor Z}

theorem rationalSplit (hz : IsNormal Z.S) (h : IsZero (Hgroup Z.S.ringCatSheaf ⊤ 1 (sheaf hz D)))
    (U V : Z.S.Opens) (hc : U ⊔ V = ⊤) (hne : Nonempty (U ⊓ V : Z.S.Opens))
    (s : Z.F) (hs : IsSection D (U ⊓ V) 1 s) :
    ∃ a b : Z.F, IsSection D U 1 a ∧ IsSection D V 1 b ∧ a - b = s := by
  let t : space hz D (U ⊓ V) := ⟨fun _ => s,fun _ => hs⟩
  obtain ⟨a,b,he⟩ := splitOnCover (S := Z.S) (sheaf hz D) h U V hc t
  let x : space hz D U := a
  let y : space hz D V := b
  let hu := PLift.up (subset_nonempty (show U ⊓ V ≤ U from inf_le_left) hne)
  let hv := PLift.up (subset_nonempty (show U ⊓ V ≤ V from inf_le_right) hne)
  exact ⟨x.val hu,y.val hv,x.property hu,y.property hv,
    congrArg (fun z : space hz D (U ⊓ V) => z.val ⟨hne⟩) he⟩

/-- Serre vanishing on the normal model of the blowup. The line
bundle being twisted is the one with the order of vanishing subtracted. -/
theorem highAmple (hz : IsNormal Z.S) (hp : IsHProjective Z.toSpec)
    (hπ : ProjectiveOver π) (hb : IsAffine B.S) (ha : AmpleCartier π D) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsZero (Hgroup Z.S.ringCatSheaf ⊤ 1 (sheaf hz (n • D))) := by
  have : IsProper Z.toSpec := isProper_of_isProjectiveMorphism _ hp
  have : IsInvertibleModule Z.S (sheaf hz D) := invertible hz D ha.1
  have hA : Stacks.Ample.IsAmple Z.S (sheaf hz D) :=
    (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple π (sheaf hz D)).mp
      ((relatively_ample hz D hπ ha.1).mpr ha)
  have : (sheaf hz 0).IsCoherent := by
    have := invertible hz 0 (zero_cartier Z)
    exact Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible Z.S (sheaf hz 0)
  obtain ⟨n₀,hn₀⟩ := Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist
    Z.toSpec (sheaf hz 0) (sheaf hz D) hA
  refine ⟨max 1 n₀,fun n hn => ?_⟩
  obtain ⟨hn,hge⟩ := max_le_iff.mp hn
  let e := tensorCongr (Y := Z.S) (Iso.refl (sheaf hz 0)) (powerIso hz D ha.1 n hn) ≪≫
    tensorIso hz 0 _ (zero_cartier Z) (multiple_cartier D ha.1 n) ≪≫
    eqToIso (congrArg (fun A => (show Z.S.Modules from sheaf hz A)) (zero_add (n • D)))
  exact (hn₀ n 1 hge one_pos).of_iso ((Hfunctor Z.S.ringCatSheaf ⊤ 1).mapIso e.symm)

/-- A section on an open neighbourhood of the full support lifts to
a global section modulo the linearly growing exceptional order. -/
theorem liftJets (hz : IsNormal Z.S) (hp : IsHProjective Z.toSpec)
    (hπ : ProjectiveOver π) (hb : IsAffine B.S) (ha : AmpleCartier π (D-E))
    (he : 0 ≤ E) (U : Z.S.Opens) (hs : support E ⊆ U)
    (ho : Nonempty (U ⊓ (⟨(support E)ᶜ,(isClosedDivisorSupport E).isOpen_compl⟩ :
      Z.S.Opens) : Z.S.Opens)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t : Z.F, IsSection (n • D) U 1 t →
      ∃ s : Z.F, IsSection (n • D) ⊤ 1 s ∧ IsSection (n • (D-E)) U 1 (t-s) := by
  let V : Z.S.Opens := ⟨(support E)ᶜ,(isClosedDivisorSupport E).isOpen_compl⟩
  have hc : U ⊔ V = ⊤ := top_unique fun x _ => or_iff_not_imp_right.mpr (fun h =>
    hs (not_not.mp h))
  obtain ⟨n₀,hn₀⟩ := highAmple hz hp hπ hb ha
  refine ⟨n₀,fun n hn t ht => ?_⟩
  have hle : n • (D - E) ≤ n • D := nsmul_le_nsmul_right (sub_le_self D he) n
  have ht' : IsSection (n • (D-E)) (U ⊓ V) 1 t := by
    rcases ht with ht|ht
    · exact Or.inl ht
    right
    intro P hP
    have h0 : E P = 0 := by
      by_contra h
      exact hP.2 (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr h,
        subset_closure (Set.mem_singleton _)⟩)
    simpa only [Finsupp.smul_apply,Finsupp.sub_apply,h0,sub_zero] using ht P hP.1
  obtain ⟨a,b,ha',hb',heq⟩ := rationalSplit hz (hn₀ n hn) U V hc ho t ht'
  have hmono {O : Z.S.Opens} {z : Z.F} (h : IsSection (n • (D-E)) O 1 z) :
      IsSection (n • D) O 1 z := by
    rcases h with h|h
    · exact .inl h
    right
    intro P hP
    exact (h P hP).trans (add_le_add le_rfl (Int.floor_mono (mul_le_mul_of_nonneg_left (hle P) (by positivity))))
  refine ⟨-b,?_,by rwa [sub_neg_eq_add,← heq,sub_add_cancel]⟩
  have hU : IsSection (n • D) U 1 (-b) := by
    have hh := (space hz (n • D) U).sub_mem
      (show (fun _ => t) ∈ space hz (n • D) U from fun _ => ht)
      (show (fun _ => a) ∈ space hz (n • D) U from fun _ => hmono ha')
    have hh' : IsSection (n • D) U 1 (t-a) := hh ⟨subset_nonempty inf_le_left ho⟩
    rwa [← heq,sub_right_comm,sub_self,zero_sub] at hh'
  have hV : IsSection (n • D) V 1 (-b) := by
    have hh := (space hz (n • D) V).neg_mem
      (show (fun _ => b) ∈ space hz (n • D) V from fun _ => hmono hb')
    exact hh ⟨subset_nonempty inf_le_right ho⟩
  by_cases h0 : -b = 0
  · exact .inl h0
  exact .inr fun P _ => (show P.val ∈ U ∨ P.val ∈ V from
    (show P.val ∈ U ⊔ V from hc.symm ▸ (show P.val ∈ (⊤ : Z.S.Opens) from trivial))).elim
    (hU.resolve_left h0 P) (hV.resolve_left h0 P)

end BCHM.BPF.Patch
end
