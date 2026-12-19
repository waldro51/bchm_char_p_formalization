module

public import BCHM.Session3.GStepsLeadingResidue
public import BCHM.Session3.GStepsCorrection
import BCHM.Session2.Sections
import BCHM.Session2.Shifts
import BCHM.Session2.AdjunctionRestriction
import Mathlib.Tactic.Abel

/-! Every high-order nonzero section in the conductor occurs as a
leading coefficient of an actual function in the complement ring. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y : Chart T}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup}

attribute [local instance] Variety.scalars

theorem ideal_inclusion {X : Variety k} {I : X.S.IdealSheafData} {D : Divisor X}
    {s : X.F} (hs : inIdeal I D s) : s ∈ IdealSections I D := by
  intro x
  obtain ⟨U,hx,t,ht,b,hn,hb,he⟩ := hs x
  refine ⟨1,fun _ => t*s,fun _ => t⁻¹,fun _ => ⟨⟨U,hx,b,hb,?_⟩,.inr fun P hp => ?_⟩,?_⟩
  · rw [X.S.algebraMap_germ_eq_germToFunctionField hx]
    exact he
  · rw [ht.2 P (hp.mem_open U.val.isOpen hx)]
    simp [ord]
  · rw [Fin.sum_univ_one,mul_comm t,mul_assoc,mul_inv_cancel₀ ht.1,mul_one]

private theorem zero_shift (hc : FullComparison p V) : Shifted V 0 0 0 := by
  let J : Shift C.setup := ⟨0,0,fun _ => ⟨0,by simp⟩,rfl,
    1,1,one_pos,by simpa using (principalUnit (X := Y.Y))⟩
  obtain ⟨G,hG,-⟩ := hc.2.1 J
  have h : Corresponds V 0 0 :=
    ⟨1,1,1,one_pos,by rw [one_smul]; exact principalUnit,restrictUnit _,
      by rw [one_smul,map_one]; exact principalUnit⟩
  have he : G = 0 := Corresponds.unique (by simpa [J] using corresponding hG) h
  exact he ▸ hG

theorem conductor_ideal (hc : FullComparison p V) :
    ∃ (I : V.T.S.IdealSheafData) (N : ℕ), I.support ≠ ⊤ ∧
      ∀ m : ℕ, N ≤ m → ∀ s : V.T.F, inIdeal I (m • V.H) s → s ∈ Restricted V 0 m := by
  obtain ⟨I,N,hI,-,h⟩ := hc.2.2 0 Fin.elim0
  refine ⟨I,N,?_,fun m hm s hs => ?_⟩
  · intro he
    have ht := hI (genericPoint V.T.S) (by rw [he]; trivial)
    rw [show Order.coheight (genericPoint V.T.S) = 0 from Order.coheight_top _] at ht
    exact (by norm_num : ¬(2:ℕ∞) ≤ 0) ht
  · have hh : (N:ℚ) ≤ m → IdealSections I (m • V.H) ⊆ Restricted V 0 m := by
      simpa using (h Fin.elim0 m 0 (by simpa using zero_shift hc)).1
    exact hh (by exact_mod_cast hm) (ideal_inclusion hs)

theorem realize_lead {m : ℕ} {L : T.F →ₗ[k] V.T.F}
    (hl : Leads V (C.t^m) L) {s : V.T.F} (hs : s ≠ 0) (h : s ∈ Restricted V 0 m) :
    ∃ f ∈ Y.C, f ≠ 0 ∧ ord Y.S (Y.ι f) = -(m:ℤ) ∧ L f = s := by
  obtain ⟨v,⟨u,hu,hv⟩,rfl⟩ := h
  have hv0 := (map_ne_zero V.transport).mp hs
  have hu0 : u ≠ 0 := by
    intro e
    rw [e] at hv
    exact hv0 (restrictUnique hv ⟨0,map_zero _,map_zero (C.N.ν.stalkMap _).hom⟩)
  have ho : ord Y.S u = 0 :=
    Adjunction.orderOfRestriction C.setup.normalX C.setup.ν.generic hv hv0
  have hsec : u ∈ Sections (m • C.P) := by simpa using hu
  obtain ⟨F,hF,-⟩ := principalExists _ hu0
  let M := F+m • C.P
  have he : 0 ≤ M := fun Q => by
    rw [show M = F+m • C.P from rfl,Finsupp.add_apply,hF.2]
    exact sectionAtPrime hsec hu0 Q
  let f := Y.ι.symm (u/(C.t^m))
  have hf : Y.ι f = u/(C.t^m) := Y.ι.apply_symm_apply _
  have ht := pow_ne_zero m C.equation.1
  have hf0 : f ≠ 0 := (map_ne_zero Y.ι).mp (hf.symm ▸ div_ne_zero hu0 ht)
  have hvf : ord Y.S (Y.ι f) = -(m:ℤ) := by
    rw [hf,ord,Scheme.ord_div _ hu0 ht,Scheme.ord_pow,
      show Y.Y.S.ord u Y.S.val = 0 from ho,
      show Y.Y.S.ord C.t Y.S.val = 1 from order_uniformizer C,mul_one,zero_sub]
  have hr : Residual Y f M := by
    refine ⟨he,?_⟩
    rw [Chart.v,hvf,Int.cast_neg,Int.cast_natCast,neg_smul,Nat.cast_smul_eq_nsmul,hf,
      div_eq_mul_inv,show M + -(m • Y.S.divisor) = F + (-1:ℤ) • (m • (Y.S.divisor-C.P)) by
        rw [smul_sub,neg_one_smul]; unfold M; abel]
    simpa only [zpow_neg_one] using
      principalMul hF (principalZPow (principalPow C.equation m) (-1))
  refine ⟨f,residual_in_complement hr,hf0,hvf,hl f v ?_⟩
  rwa [hf,div_mul_cancel₀ _ ht]

end BCHM.Graphs.SystemGap
end
