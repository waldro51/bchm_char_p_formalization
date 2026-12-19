module

public import BCHM.Types.NefReduction
public import BCHM.Session5.Avoid
public import BCHM.Session2.ResolutionLocus
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocus
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! The quasi-finite locus of a graph projection over a normal variety. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
variable {k : Type u} [Field k] {X W : Variety k}

theorem pointUnique {a : W.S ⟶ X.S} {x y : W.S} (hi : IsoAt a (a x))
    (h : a y = a x) : y = x := by
  obtain ⟨O,hx,hi⟩ := hi
  let v : a ⁻¹ᵁ O := ⟨x,hx⟩
  let u : a ⁻¹ᵁ O := ⟨y,show a y ∈ O from h.symm ▸ hx⟩
  apply congrArg Subtype.val (show u = v from ?_)
  apply (a ∣_ O).homeomorph.injective
  exact Subtype.ext ((morphismRestrict_base_coe a O u).trans
    (h.trans (morphismRestrict_base_coe a O v).symm))

theorem isoAtOfQuasiFinite (a : Modification W X) (hn : IsNormal X.S)
    (x : W.S) (hx : a.f.QuasiFiniteAt x) : IsoAt a.f (a.f x) := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  let S := {V : X.S.Opens | IsIso (a.f ∣_ V)}
  let U := ⨆ V : S, V.val
  have hU : IsGreatest S U := by
    refine ⟨Resolution.iso_of_local _ _ ?_,fun V hV => le_iSup
      (fun V : S => V.val) ⟨V,hV⟩⟩
    intro y hy
    obtain ⟨V,hV⟩ := Opens.mem_iSup.mp hy
    exact ⟨V.val,hV,V.property⟩
  have := hn.stalk_normal (a.f x)
  have hr : IsNormalRing (X.S.presheaf.stalk (a.f x)) :=
    fun p _ => ⟨inferInstance,isIntegrallyClosed_of_isLocalization
      (S := Localization.AtPrime p) (M := p.primeCompl) p.primeCompl_le_nonZeroDivisors⟩
  exact ⟨U,mem_maximal_isomorphism_open_of_quasiFiniteAt_of_isNormal
    a.f a.birational U hU (a.f x) hr x rfl ⟨finiteTypeAt_of_locallyOfFiniteType _ _,hx⟩,hU.1⟩

theorem openAroundFibre (hn : IsNormal X.S) (G : Graph X)
    (V : G.Y.S.Opens) (w : G.Γ.S) (hw : IsClosed ({w} : Set G.Γ.S)) (hv : G.q w ∈ V)
    (hq : ∀ z, G.q z = G.q w → IsClosed ({z} : Set G.Γ.S) → G.p.f.QuasiFiniteAt z) :
    (∀ z : G.Γ.S, G.q z = G.q w → IsoAt G.p.f (G.p.f z)) ∧
      ∃ (O : X.S.Opens) (V' : G.Y.S.Opens), V' ≤ V ∧ G.q w ∈ V' ∧ G.ProperOpen O V' := by
  have := isProper_of_isProjectiveMorphism G.p.f G.p.projective.1
  have := isProper_of_isProjectiveMorphism G.q G.proj.1
  have := varietyFiniteType G.Γ
  have := LocallyOfFiniteType.jacobsonSpace G.Γ.toSpec
  let A := G.p.f.quasiFiniteLocus
  have hz (z : G.Γ.S) (he : G.q z = G.q w) : z ∈ A := by
    by_contra hm
    have hc := closedImage G.q G.proj.2 w hw
    obtain ⟨u,⟨hu,hu'⟩,hcl⟩ := nonempty_inter_closedPoints
      (Z := (G.q ⁻¹' {G.q w}) ∩ (A : Set G.Γ.S)ᶜ) ⟨z,he,hm⟩
      ((hc.preimage G.q.continuous).inter A.isOpen.isClosed_compl).isLocallyClosed
    exact hu' (hq u hu hcl)
  let B : G.Y.S.Opens := V ⊓ ⟨_,
    (G.q.isClosedMap _ A.isOpen.isClosed_compl).isOpen_compl⟩
  have hb : G.q w ∈ B := ⟨hv,fun ⟨z,hm,he⟩ => hm (hz z he)⟩
  let O : X.S.Opens := ⟨_,
    (G.p.f.isClosedMap _ (G.q ⁻¹ᵁ B).isOpen.isClosed_compl).isOpen_compl⟩
  have hB (z : G.Γ.S) (h : G.q z ∈ B) : IsoAt G.p.f (G.p.f z) :=
    isoAtOfQuasiFinite G.p hn z (show z ∈ A from by_contra fun he => h.2 ⟨z,he,rfl⟩)
  have he : G.p.f ⁻¹ᵁ O = G.q ⁻¹ᵁ B := by
    ext z
    constructor
    · exact fun h => by_contra fun he => h ⟨z,he,rfl⟩
    rintro h ⟨t,ht,he⟩
    exact ht ((pointUnique (a := G.p.f) (hB z h) he).symm ▸ h)
  refine ⟨fun z h => isoAtOfQuasiFinite G.p hn z (hz z h),O,B,inf_le_left,hb,
    ⟨G.q w,hb⟩,Resolution.iso_of_local _ _ ?_,he⟩
  intro x hx
  obtain ⟨z,rfl⟩ := Resolution.surjective G.p x
  exact hB z (show z ∈ G.q ⁻¹ᵁ B from he ▸ (show z ∈ G.p.f ⁻¹ᵁ O from hx))

end BCHM.NR
end
