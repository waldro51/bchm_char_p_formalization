module

import BCHM.Session5.DesGraph
public import BCHM.Session5.DesFlattenBase
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith

/-! The finite normalization of the graph does not increase fibre
dimensions. The resolution changes only vertical loci. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Flatten
variable {k : Type u} [Field k] {X Z V G T W : Variety k}

lemma smallImage (ν : Modification T G) (hν : AlgebraicGeometry.IsFinite ν.f)
    (g : G.S ⟶ V.S) {r : ℕ} (hd : topologicalKrullDim T.S = topologicalKrullDim V.S + r)
    (hg : ∀ y : G.S, topologicalKrullDim (closure ({y} : Set G.S)) ≤
      topologicalKrullDim (closure ({g y} : Set V.S)) + r)
    (t : T.S) (ht : Order.coheight t = 1) (hc : 2 ≤ Order.coheight (g (ν.f t))) :
    False := by
  let y := ν.f t
  let v := g y
  have hsub : closure ({t} : Set T.S) ⊆ ν.f ⁻¹' closure ({y} : Set G.S) :=
    closure_minimal (Set.singleton_subset_iff.mpr (subset_closure (Set.mem_singleton y)))
      (isClosed_closure.preimage ν.f.continuous)
  have hle := (topologicalKrullDim_le_of_subset hsub).trans
    (GeneralFibre.finitePreimage isClosed_closure)
  have hlt : topologicalKrullDim T.S + 1 ≤ topologicalKrullDim T.S := by
    calc
      topologicalKrullDim T.S + 1
          = topologicalKrullDim (closure ({t} : Set T.S)) + 1 + 1 := by
            rw [GeneralFibre.codim t,ht]; rfl
      _ ≤ topologicalKrullDim (closure ({v} : Set V.S)) + r + 1 + 1 :=
        add_le_add (add_le_add (hle.trans (hg y)) le_rfl) le_rfl
      _ = topologicalKrullDim (closure ({v} : Set V.S)) + (2 : WithBot ℕ∞) + r := by
        rw [show (2 : WithBot ℕ∞) = 1 + 1 by norm_num]
        ac_rfl
      _ ≤ topologicalKrullDim (closure ({v} : Set V.S)) +
          (Order.coheight v : WithBot ℕ∞) + r :=
        add_le_add (add_le_add le_rfl (by
          rw [show (2 : WithBot ℕ∞) = ↑(2 : ℕ∞) by norm_num]
          exact WithBot.coe_le_coe.mpr hc)) le_rfl
      _ = topologicalKrullDim T.S := by rw [hd,GeneralFibre.codim v]
  rw [dimensionNat T] at hlt
  generalize ((topologicalKrullDim T.S).unbotD 0).toNat = n at hlt
  exact Nat.not_succ_le_self n (by exact_mod_cast hlt)

lemma localIso {Y S : Scheme.{u}} (f : Y ⟶ S) (x : Y) (hi : IsoAt f (f x)) :
    IsIso (f.stalkMap x) := by
  obtain ⟨U,hU,h⟩ := hi
  let j := (f ⁻¹ᵁ U).ι
  let y : (f ⁻¹ᵁ U).toScheme := ⟨x,hU⟩
  have hq : IsOpenImmersion (j ≫ f) := by
    rw [show j ≫ f = (f ∣_ U) ≫ U.ι from (morphismRestrict_ι _ _).symm]
    infer_instance
  have hjq : IsIso ((j ≫ f).stalkMap y) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at hjq
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (f.stalkMap (j y)) (j.stalkMap y)
    inferInstance hjq

lemma normalOver (a : Modification G X) (hx : IsNormal X.S)
    (U : X.S.Opens) [Nonempty (a.f ⁻¹ᵁ U).toScheme] (hi : IsIso (a.f ∣_ U)) :
    IsNormal (a.f ⁻¹ᵁ U).toScheme := by
  let j := (a.f ⁻¹ᵁ U).ι
  have hq : IsOpenImmersion (j ≫ a.f) := by
    rw [show j ≫ a.f = (a.f ∣_ U) ≫ U.ι from (morphismRestrict_ι _ _).symm]
    infer_instance
  have := isIntegral_of_isOpenImmersion (a.f ⁻¹ᵁ U).ι
  apply (isNormal_iff_stalk_normal _).mpr
  intro y
  let e := (asIso ((j ≫ a.f).stalkMap y)).commRingCatIsoToRingEquiv
  exact ⟨inferInstance, @IsIntegrallyClosed.of_equiv _ _ _ _ e (hx.stalk_normal _)⟩

lemma horizontal (a : Modification G X) (hx : Regular X)
    (ν : Modification T G) (hν : AlgebraicGeometry.IsFinite ν.f)
    (w : Modification W T) (hw : ∀ t, IsRegularLocalRing (T.S.presheaf.stalk t) → IsoAt w.f t)
    (F : Prime W) (hi : IsoAt a.f (a.f (ν.f (w.f F.val)))) :
    Order.coheight (a.f (ν.f (w.f F.val))) = 1 := by
  let y := w.f F.val
  let z := ν.f y
  have ha := localIso a.f z hi
  obtain ⟨U,hU,h⟩ := hi
  let O := a.f ⁻¹ᵁ U
  have : Nonempty O.toScheme := ⟨⟨z,hU⟩⟩
  have : Nonempty (ν.f ⁻¹ᵁ O).toScheme := ⟨⟨y,hU⟩⟩
  have := isIntegral_of_isOpenImmersion O.ι
  have := isIntegral_of_isOpenImmersion (ν.f ⁻¹ᵁ O).ι
  have := normalOver a (normalOfRegular hx) U h
  have hν' := isIso_of_isIntegralHom_of_isBirational_of_isNormal _ (ν.birational.morphismRestrict O)
  have hν'' := localIso ν.f y ⟨O,hU,hν'⟩
  have hy : IsRegularLocalRing (T.S.presheaf.stalk y) := by
    have := hx (a.f z)
    have : IsRegularLocalRing (G.S.presheaf.stalk z) :=
      IsRegularLocalRing.of_ringEquiv (asIso (a.f.stalkMap z)).commRingCatIsoToRingEquiv
    exact IsRegularLocalRing.of_ringEquiv (asIso (ν.f.stalkMap y)).commRingCatIsoToRingEquiv
  have hw' := localIso w.f F.val (hw y hy)
  let e := asIso (a.f.stalkMap z) ≪≫ asIso (ν.f.stalkMap y) ≪≫ asIso (w.f.stalkMap F.val)
  have hd := ringKrullDim_eq_of_ringEquiv e.commRingCatIsoToRingEquiv
  rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight,F.property] at hd
  exact WithBot.coe_injective hd

lemma finiteP {p b : ℕ} [Fact p.Prime] [CharP k p]
    (hb : ∃ z : Fin (p^b) → k, ∀ t : k, ∃ a : Fin (p^b) → k, t = ∑ i, a i ^ p * z i) :
    (frobenius k p).Finite := by
  obtain ⟨z,hz⟩ := hb
  letI := (frobenius k p).toAlgebra
  letI : Module k k := Algebra.toModule
  change Module.Finite k k
  refine ⟨⟨Finset.univ.image z,top_unique fun x _ => ?_⟩⟩
  obtain ⟨a,rfl⟩ := hz x
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ (a i) (Submodule.subset_span (Finset.mem_image_of_mem z hi))

lemma strongPolar (a : Modification W X) (hx : Regular X) (hw : Regular W) :
    ∃ G : Divisor W, Cartier G ∧ 0 ≤ G ∧ Ample a.f (-G) ∧
      ∀ E, Exceptional a E → 0 < G E := by
  obtain ⟨D,hd,he,hp,hs⟩ := exceptionalPolarization a hx hw
  obtain ⟨G,hg,hG,hg',hS⟩ := compositePolarization (normalOfRegular hx) a
    (Modification.identity W) a (Category.id_comp _) hw hw D hd he hp hs
  exact ⟨G,hg,hG,hg',fun E hE => lt_of_le_of_ne (hG E) (Ne.symm ((hS E).mpr hE))⟩

end BCHM.NV.Flatten
end
