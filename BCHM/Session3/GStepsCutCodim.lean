module

public import BCHM.Session3.GStepsCutSupport
import BCHM.Session4.FibreDimensions
import BCHM.Session2.ResolutionGraph
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A divisor newly appearing on the normalized cut has centre in
the changing locus. Over the common isomorphism locus its ambient
codimension would have to be two on both sides. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Inversion Session4
variable {k : Type u} [Field k] {X Y W U : Variety k} {P : Prime X}

private theorem cuts_strict (N : PrimeNormalization P) : StrictMono N.ν := by
  have := N.closed
  have := N.finite
  have : AlgebraicGeometry.IsFinite N.ν := by unfold PrimeNormalization.ν; infer_instance
  intro x y h
  have hs := Scheme.le_iff_specializes.mp h.le
  refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr (hs.map N.ν.continuous),?_⟩
  intro hxy
  have he : N.ν x = N.ν y :=
    (Specializes.antisymm (Scheme.le_iff_specializes.mp hxy) (hs.map N.ν.continuous)).eq
  let F := N.ν ⁻¹' ({N.ν y} : Set X.S)
  have : DiscreteTopology F := isDiscrete_iff_discreteTopology.mp
    (N.ν.isDiscrete_preimage_singleton (N.ν y))
  have ht : (⟨y,rfl⟩ : F) ⤳ ⟨x,he⟩ := Topology.IsInducing.subtypeVal.specializes_iff.mp hs
  exact h.ne (congrArg Subtype.val ht.eq.symm)

private theorem cuts_lt_top (x : X.S) (hx : x ≠ ⊤) : x < ⊤ :=
  lt_iff_le_not_ge.mpr ⟨le_top,fun h => hx
    (Specializes.antisymm (Scheme.le_iff_specializes.mp h) (genericPoint_specializes x)).eq⟩

/-- A point of the normalization is a prime divisor if and only if
the image has codimension two in the ambient variety. -/
theorem cut_codim (N : PrimeNormalization P) (x : N.T.S) :
    Order.coheight x = 1 ↔ Order.coheight (N.ν x) = 2 := by
  have hi := N.closed
  have hf := N.finite
  have : AlgebraicGeometry.IsFinite N.ν := by unfold PrimeNormalization.ν; infer_instance
  have hc : Order.coheight (N.ν (⊤ : N.T.S)) = 1 := by
    change Order.coheight (N.ν (genericPoint N.T.S)) = 1
    rw [(generic_prime N).1,P.property]
  constructor
  · intro hx
    have hx' : x < ⊤ := cuts_lt_top x (by
      intro h; rw [h,Order.coheight_top] at hx; exact zero_ne_one hx)
    refine le_antisymm ?_ (by
      simpa only [hc,one_add_one_eq_two] using Order.coheight_add_one_le (cuts_strict N hx'))
    have hp : ProjectiveOver N.ν :=
      ⟨Resolution.finiteProjective _,
        by rw [PrimeNormalization.ν,Category.assoc,N.overK,N.n.projective.2]⟩
    have h := dimClosure hp 0 (fun y =>
      by simpa using topologicalKrullDim_zero_of_discreteTopology (N.ν.fiber y)) x
    rw [Nat.cast_zero,zero_add] at h
    have he : topologicalKrullDim X.S = topologicalKrullDim N.T.S + 1 := by
      have hi' : topologicalKrullDim N.S.S = topologicalKrullDim (closure {P.val}) :=
        (N.i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
          (Homeomorph.setCongr N.image)).isHomeomorph.topologicalKrullDim_eq
      rw [dimensionOfModification N.n,hi',dimensionAt X P.val,P.property,WithBot.coe_one]
    let y := N.ν x
    let c := topologicalKrullDim (closure ({y} : Set X.S))
    obtain ⟨n,hn⟩ := dimensionNatural X
    have ht : c ≠ ⊤ := ne_of_lt (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans_lt
      (hn.trans_lt (lt_top_iff_ne_top.mpr (natCast_ne_top_withBot _))))
    have hb : c ≠ ⊥ := fun e => ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp e).false
      ⟨y,subset_closure (Set.mem_singleton _)⟩
    let m := (c.unbotD 0).toNat
    have hm : c = (m : WithBot ℕ∞) := eq_natCast_unbotD_toNat hb ht
    have hh : (m : WithBot ℕ∞) + (Order.coheight y : WithBot ℕ∞) ≤ m + 2 := by
      rw [← hm]
      unfold c
      rw [← dimensionAt X y,he,dimensionAt N.T x,hx,WithBot.coe_one,add_assoc,one_add_one_eq_two]
      exact add_le_add_left h _
    exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top m)).mp
      (show (m : ℕ∞) + Order.coheight y ≤ m + 2 by
        apply WithBot.coe_le_coe.mp
        simpa only [WithBot.coe_add,WithBot.coe_natCast,WithBot.coe_ofNat] using hh)
  · intro hx
    have hx' : x < ⊤ := cuts_lt_top x (by intro h; rw [h,hc] at hx; norm_num at hx)
    refine le_antisymm ?_ (by simpa using Order.coheight_add_one_le hx')
    rw [Order.coheight_eq_iSup_gt_coheight]
    refine iSup₂_le fun y hy => ?_
    by_cases h : y = ⊤
    · simp [h]
    have h₁ := Order.coheight_add_one_le (cuts_strict N (cuts_lt_top y h))
    have h₂ := Order.coheight_add_one_le (cuts_strict N hy)
    have hh := (add_le_add_left h₁ 1).trans h₂
    rw [hc,hx] at hh
    norm_num at hh

private theorem image_codim (a : Modification Y X) (x : Y.S) (h : IsoAt a.f (a.f x)) :
    Order.coheight (a.f x) = Order.coheight x := by
  obtain ⟨V,hV,hiso⟩ := h
  let y : (a.f ⁻¹ᵁ V).toScheme := ⟨x,hV⟩
  calc
    _ = Order.coheight ((a.f ∣_ V) y) := by
      rw [← morphismRestrict_base_coe a.f V y]
      exact coheight_eq_of_isOpenImmersion V.ι
    _ = Order.coheight y := coheight_eq_of_isOpenImmersion (a.f ∣_ V)
    _ = Order.coheight x := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι).symm

theorem common_codim {Q : Prime Y} (N : PrimeNormalization P) (T : PrimeNormalization Q)
    (a : Modification X W) (b : Modification Y W) {x : N.T.S} {y : T.T.S}
    (ha : IsoAt a.f (a.f (N.ν x))) (hb : IsoAt b.f (b.f (T.ν y)))
    (he : a.f (N.ν x) = b.f (T.ν y)) :
    Order.coheight x = 1 ↔ Order.coheight y = 1 := by
  rw [cut_codim,cut_codim,← image_codim a _ ha,← image_codim b _ hb,he]

end BCHM.Graphs.Cuts
end
