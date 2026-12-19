module

public import BCHM.Session2.BundleOrder
import BCHM.Session2.PencilExtend
public import BCHM.Session2.CutPoint
import BCHM.Session2.Primitive
import BCHM.Session2.Residues
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Evaluation at the generic point of the reduced axis. The residue
field there is the base field of rational functions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel.Axis
open Cuts Primitive
variable {k : Type u} [Field k] {S : Variety k} {N : Divisor S}
  {B : Prebundle N} {σ : Bool} (A : Axis B σ)

def coeff : S.F →+* B.T.S.presheaf.stalk A.P.val := atMap B.π _ A.center

theorem coeff_eq (c : S.F) :
    algebraMap _ B.T.S.functionField (A.coeff c) = B.ι c := by
  have h := restrict_at B.π _ A.center c
  have e : value S (genericPoint S.S) c = c := by
    change S.S.presheaf.stalkSpecializes (specializes_refl (genericPoint S.S)) c = c
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  rw [e] at h
  exact restrictUnique h (B.pull _)

def j : S.F →+* ResidueField (B.T.S.presheaf.stalk A.P.val) :=
  (IsLocalRing.residue _).comp A.coeff

theorem reduces (hn : IsNormal S.S) (V : S.S.affineOpens) (hv : Nonempty V.val)
    (a : Γ(B.T.S,openChart B σ V)) :
    ∃ c : S.F, A.j c = IsLocalRing.residue _ (B.T.S.presheaf.germ _ _ (A.mem V hv) a) ∧
      ∀ x ∈ V.val, Reg x c := by
  obtain ⟨c,hc,h,_⟩ := A.sectionTerm hn V hv a
  refine ⟨c,?_,hc⟩
  have ht := h A.P.val A.outside (A.mem V hv).2
  rw [← A.coeff_eq,← map_sub,vanGerm] at ht
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [j,RingHom.comp_apply,← map_sub,residue_eq_zero_iff,mem_maximalIdeal,mem_nonunits_iff]
  exact ht

theorem evaluate (hn : IsNormal S.S) :
    ∃ v : B.T.S.presheaf.stalk A.P.val →+* S.F, IsLocalHom v ∧
      (∀ a, v (A.coeff a) = a) ∧
      ∀ (V : S.S.affineOpens) (hv : Nonempty V.val)
        (a : Γ(B.T.S,openChart B σ V)) (x : S.S), x ∈ V.val →
          Reg x (v (B.T.S.presheaf.germ _ _ (A.mem V hv) a)) := by
  have hs (r : B.T.S.presheaf.stalk A.P.val) : ∃ c, A.j c = IsLocalRing.residue _ r := by
    obtain ⟨V,hv,a,b,hb,he⟩ := A.fraction r
    obtain ⟨c,hc,_⟩ := A.reduces hn V hv a
    obtain ⟨d,hd,_⟩ := A.reduces hn V hv b
    refine ⟨c/d,?_⟩
    rw [map_div₀,hc,hd,← he,map_mul,mul_div_cancel_right₀ _ (hb.map (IsLocalRing.residue _)).ne_zero]
  obtain ⟨v,hv⟩ := PencilExtension.liftRing (IsLocalRing.residue _) A.j A.j.injective hs
  refine ⟨v,⟨fun r hr => ?_⟩,fun a => A.j.injective (hv _),?_⟩
  · by_contra h
    have h0 : IsLocalRing.residue _ r = 0 := (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr h)
    exact (hr.map A.j).ne_zero ((hv _).trans h0)
  intro V hV a x hx
  obtain ⟨c,hc,hr⟩ := A.reduces hn V hV a
  rw [A.j.injective ((hv _).trans hc.symm)]
  exact hr _ hx

end BCHM.Comparison.BundleModel.Axis
end
