module

public import BCHM.Types.Graphs
public import BCHM.Session2.FoundationsParameters
import BCHM.Session5.Residues
import BCHM.Session5.DesDefect
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Testing top cohomology on a minimal affine cover

The last cochain group of the ordered Čech complex has one chamber.
Use the dual coordinates of Session 2 to detect the quotient by the
sum of its faces. Neither this argument nor finiteness of the Weil
section spaces needs the ground field to be perfect.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Canonical
open Foundations
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {s : ℕ}

private theorem omit_face (V : Fin (s+2) → X.S.Opens) (i : Fin (s+2)) :
    (⨅ j, ⨅ _ : j ≠ i, V j) = ⨅ j, V (i.succAbove j) := by
  apply le_antisymm
  · exact le_iInf fun j => iInf₂_le (i.succAbove j) (i.succAbove_ne j)
  · refine le_iInf fun j => le_iInf fun hj => ?_
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hj
    exact iInf_le _ a

private theorem constant_mul {U : X.S.Opens} {D : Divisor X} {x : X.F}
    (h : IsSection D U 1 x) (c : k) : IsSection D U 1 (c • x) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  by_cases hz : x = 0
  · exact Or.inl (by simp [hz])
  refine Or.inr fun P hp => ?_
  let f := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
  have hu := (isUnit_iff_ne_zero.mpr hc).map f.hom
  have he : Scheme.ord (algebraMap k X.F c) P.val = 0 :=
    Scheme.ord_of_isUnit hu (Opens.mem_top _)
  rw [Algebra.smul_def,ord,Scheme.ord_mul ((map_ne_zero (algebraMap k X.F)).mpr hc) hz,
    he,zero_add]
  exact h.resolve_left hz P hp

private def faces (hx : IsNormal X.S) (D : Divisor X) (V : Fin (s+2) → X.S.Opens) :
    Submodule k X.F where
  carrier := {f | ∃ g : Fin (s+2) → X.F, (∀ i, IsSection D (⨅ j, ⨅ _ : j ≠ i, V j) 1 (g i)) ∧
    ∑ i, g i = f}
  zero_mem' := ⟨fun _ => 0,fun _ => .inl rfl,by simp⟩
  add_mem' := by
    rintro _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
    exact ⟨fun i => g i + h i,fun i => Residues.addSections hx (hg i) (hh i),
      Finset.sum_add_distrib⟩
  smul_mem' := by
    rintro c _ ⟨g,hg,rfl⟩
    exact ⟨fun i => c • g i,fun i => constant_mul (hg i) c,(Finset.smul_sum ..).symm⟩

private theorem face_mem (hx : IsNormal X.S) (D : Divisor X) (V : Fin (s+2) → X.S.Opens)
    (i : Fin (s+2)) {f : X.F} (hf : IsSection D (⨅ j, V (i.succAbove j)) 1 f) :
    f ∈ faces hx D V := by
  refine ⟨fun j => if j = i then f else 0,fun j => ?_,by simp⟩
  by_cases h : j = i
  · subst j
    simpa only [ite_true,omit_face] using hf
  · exact .inl (if_neg h)

theorem top_iff (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (D : Divisor X) (hc : Cartier D) (V : Rational.Atlas X (s+2)) :
    TopClass (s+1) V.U D ↔ 0 < Rational.dimension hx D (s+1) := by
  obtain ⟨w,hw,hinj,hsur⟩ := Rational.Ordered.dual hx D V hp hc
  constructor
  · rintro ⟨f,_,hf,h⟩
    have hn : f ∉ faces hx D V.U := h
    obtain ⟨l,hl,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hv : Rational.Ordered.Vanish D V l := by
      intro i g hg
      apply (Submodule.mem_bot k).mp
      rw [← he]
      exact ⟨_,face_mem hx D V.U i hg,rfl⟩
    by_contra! hz
    exact hl (hinj l hv (fun i => absurd i.isLt (not_lt.mpr
      (hz.trans (Nat.zero_le _)))) f hf)
  · intro h
    let i : Fin (Rational.dimension hx D (s+1)) := ⟨0,h⟩
    obtain ⟨l,hl,he⟩ := hsur (fun _ => 1)
    have hv : l (w i) ≠ 0 := (he i).trans_ne one_ne_zero
    refine ⟨w i,fun e => hv (by rw [e,map_zero]),hw i,?_⟩
    rintro ⟨g,hg,hg'⟩
    apply hv
    rw [← hg',map_sum]
    exact Finset.sum_eq_zero fun j _ => hl j (g j) (by rw [← omit_face]; exact hg j)

theorem has_section (hx : IsNormal X.S) (hp : IsHProjective X.toSpec) (D : Divisor X) :
    0 < hZero D ↔ ∃ f : X.F, f ≠ 0 ∧ IsSection D ⊤ 1 f := by
  have := NV.Increment.finiteSections hx hp D
  rw [NV.Increment.hZero_eq hx,Module.finrank_pos_iff_of_free]
  constructor
  · intro h
    obtain ⟨f,hf⟩ := exists_ne (0 : BB.sectionSpace hx D)
    exact ⟨f.val,fun e => hf (Subtype.ext e),f.property⟩
  · rintro ⟨f,hf,h⟩
    exact ⟨⟨⟨f,h⟩,0,fun e => hf (congrArg Subtype.val e)⟩⟩

theorem test (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (s : ℕ) (_hd : topologicalKrullDim X.S = (s+1 : ℕ)) (K : Divisor X)
    (hi : IntegralDiv K)
    (h : ∀ D : Divisor X, Cartier D → hZero (K-D) = Rational.dimension hx D (s+1)) :
    DualityTest (s+1) K := by
  refine ⟨hi,fun D hc V hv he => ?_⟩
  let W : Rational.Atlas X (s+2) :=
    ⟨V,fun i => (hv i).1,fun i => (hv i).2.to_subtype,fun x =>
      Opens.mem_iSup.mp (show x ∈ iSup V by rw [he]; exact trivial)⟩
  exact (top_iff hx hp D hc W).trans (by rw [← h D hc]; exact has_section hx hp _)

end BCHM.Graphs.Canonical
end
