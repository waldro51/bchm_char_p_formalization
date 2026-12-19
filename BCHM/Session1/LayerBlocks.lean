module

public import BCHM.Session1.LayerFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Products of framed systems and their ambient and local growth. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module Stacks.HProjective
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1.Loss
open Degree
attribute [local instance] Variety.scalars stalkScalar residueScalar
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {H D : Divisor X} {x : X.S} {s : X.F}
  {A B : Submodule k (X.S.presheaf.stalk x)}

structure Framed (π : X.S ⟶ U.S) (x : X.S) (H : Divisor X)
    (A : Submodule k (X.S.presheaf.stalk x)) : Prop where
  ample : IntegralAmple π H
  fg : A.FG
  one : 1 ∈ A
  localizes : Clears (reduce X x) A
  frame : ∃ s, GeneratesAt H 1 s x ∧ Generating H (liftSpace s (A.map (incl X x).toLinearMap))

lemma framed_system (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (hh : IntegralAmple π H) (ha : BB.AffineSystem H)
    (hp : ∀ m : ℕ, 0 < m → sections H m = (sections H 1)^m) (x : X.S) :
    ∃ A, Framed π x H A := by
  obtain ⟨s,V,hv,hs⟩ := ha.2 x
  have hg := (hs.2.2.2 x).mp hv
  let A := localSpace x H s
  have he := image_local hx hg
  have hf := sections_finite hx hu hπ H 1
  have hfg : A.FG := by
    rw [← he] at hf
    refine Submodule.fg_of_fg_map (incl X x).toLinearMap
      (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective _ X.S.functionField)) ?_
    exact Submodule.fg_of_fg_map _ (LinearMap.ker_eq_bot.mpr
      (fun a b h => mul_left_cancel₀ hs.1 h)) hf
  refine ⟨A,hh,hfg,?_,local_clears hv hs A ?_,s,hg,?_⟩
  · change s * incl X x 1 ∈ sections H 1
    rw [map_one,mul_one]
    exact Submodule.subset_span hs.2.1
  · intro m hm
    rw [hp m hm,← he,liftSpace_pow,Submodule.map_pow]
  · rw [he]
    refine ⟨hf,le_rfl,?_,?_⟩
    · intro y
      obtain ⟨t,W,hw,ht⟩ := ha.2 y
      exact ⟨t,Submodule.subset_span ht.2.1,(ht.2.2.2 y).mp hw⟩
    intro n y
    obtain ⟨m,t,hm,ht,_,ht'⟩ := clear_family hu hh.1 hh.2 y
    refine ⟨m,t,ht,fun i => ?_⟩
    rw [← hp m hm]
    exact Submodule.subset_span (ht' i)

lemma framed_multiple (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (x : X.S) (hh : AmpleCartier π H) :
    ∃ m : ℕ, 0 < m ∧ ∃ A, Framed π x (m • H) A := by
  obtain ⟨p,hp,hp'⟩ := BB.affinePower hu hh
  have h := IntegralAmple.multiple (show IntegralAmple π H from ⟨hh.1,ampleOfCartier hh⟩) hp
  obtain ⟨⟨q,hq,hpow⟩,_⟩ := sections_polynomial hx hu hπ h.1 h.2
  refine ⟨q*p,Nat.mul_pos hq hp,?_⟩
  rw [mul_smul]
  apply framed_system hx hu hπ (h.multiple hq) (hp'.power hq)
  intro m hm
  rw [← section_scale,← mul_smul,section_scale,section_scale,hpow m hm]

lemma Framed.mul (ha : Framed π x H A) (hb : Framed π x D B) :
    Framed π x (H+D) (A*B) := by
  refine ⟨ha.ample.add hb.ample,ha.fg.mul hb.fg,?_,?_,?_⟩
  · simpa using Submodule.mul_mem_mul ha.one hb.one
  · intro n y
    obtain ⟨m,z,hz,hz₀,hy⟩ := ha.localizes y
    have h (u) (hu : u ∈ A^m) : u ∈ (A*B)^m := by
      rw [mul_pow]
      simpa using Submodule.mul_mem_mul hu (B.pow_mem_pow hb.one m)
    exact ⟨m,z,h _ hz,hz₀,fun i => h _ (hy i)⟩
  obtain ⟨s,⟨hs,V,hv,hv'⟩,hs'⟩ := ha.frame
  obtain ⟨t,⟨ht,W,hw,hw'⟩,ht'⟩ := hb.frame
  refine ⟨s*t,⟨mul_ne_zero hs ht,V ⊓ W,⟨hv,hw⟩,fun P hP => ?_⟩,?_⟩
  · rw [ord,Scheme.ord_mul hs ht,Int.cast_add,Finsupp.add_apply]
    change (ord P s : ℝ) + (ord P t : ℝ) + _ = _
    linarith [hv' P hP.1,hw' P hP.2]
  rw [Submodule.map_mul,← liftSpace_mul]
  exact hs'.mul ht'

lemma Framed.pow (ha : Framed π x H A) {m : ℕ} (hm : 0 < m) :
    Framed π x (m • H) (A^m) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using ha
  | succ m _ ih => rw [succ_nsmul,pow_succ]; exact ih.mul ha

theorem framed_grid {r : ℕ} [Nonempty (Fin r)] {E : Fin r → Divisor X}
    {L : Fin r → Submodule k (X.S.presheaf.stalk x)}
    (h : ∀ i, Framed π x (E i) (L i)) (y : Fin r → ℕ) (hy : ∀ i, 0 < y i) :
    Framed π x (mix E (weights y)) (grid L y) := by
  rw [mix_weights]
  unfold grid
  suffices ∀ s : Finset (Fin r), s.Nonempty →
      Framed π x (∑ i ∈ s, y i • E i) (∏ i ∈ s, L i ^ y i) from this _ Finset.univ_nonempty
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simpa using (h i).pow (hy i)
    exact ((h i).pow (hy i)).mul (ih hne)

end BCHM.Session1.Loss
end
