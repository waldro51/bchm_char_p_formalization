module
public import BCHM.Session2.Primitive
import BCHM.Session3.GStepsSupport

public import BCHM.Session2.WallPolar
import BCHM.Session2.PencilExpansion
import BCHM.Session2.Residues
import BCHM.Session2.LocalOrders
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! At the first chart the extra order at the first neighbour removes the
possible pole along the cut. Work at any point of the first strict transform
over the generic crossing. Divisibility in the reduced first floor follows
one factor of the second parameter at a time. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Primitive
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R : FanModel F W} {p : Modification R.Y X}
  {B : View R i Y} {ν : Normalization D.S Z}

theorem vanishMul {x : X.S} {f g : X.F} (hf : Reg x f) (hg : g ∈ van x) :
    f*g ∈ van x := by
  obtain ⟨u,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hg
  exact ⟨u*v,(IsLocalRing.maximalIdeal _).mul_mem_left u hv,map_mul (algebraMap _ X.S.functionField) _ _⟩

theorem vanishPow {x : X.S} {f : X.F} (hf : f ∈ van x) (n : ℕ) : f^(n+1) ∈ van x := by
  rw [pow_succ]
  exact vanishMul (pow_mem (show f ∈ InitialForm.germs x from regular hf) n) hf

theorem restrictSub {f g : X.F} {s t : Z.F} (h : RestrictsFunction ν.ι f s)
    (h' : RestrictsFunction ν.ι g t) : RestrictsFunction ν.ι (f-g) (s-t) := by
  obtain ⟨u,rfl,rfl⟩ := h
  obtain ⟨v,rfl,rfl⟩ := h'
  exact ⟨u-v,map_sub _ _ _,map_sub (ν.ι.stalkMap _).hom _ _⟩

theorem axes (C : Crossing D) : D.S.val ⤳ C.x ∧ D.A.val ⤳ C.x := by
  have h : C.x ∈ D.S.locus ∩ D.A.locus := by rw [C.cut];exact subset_closure rfl
  exact ⟨specializes_iff_mem_closure.mpr h.1,specializes_iff_mem_closure.mpr h.2⟩

theorem avoidsAt {H : Divisor X} {x : X.S} (h : x ∉ support H)
    {L : Prime X} (hl : L.val ⤳ x) : H L = 0 := by
  by_contra h'
  exact h (hl.mem_closed (Graphs.support_closed _) (Graphs.support_of_coeff h'))

theorem uZero (G : Cut C) : G.reduces C.u 0 := by
  have hx := D.dlt.1.2.1.1
  have hr : Reg C.x C.u := regOfLocal hx (.inr fun Q h => by
    have he := C.divu.2 Q
    rw [Finsupp.sub_apply,avoidsAt C.avoids.2 h,sub_zero] at he
    simpa only [Finsupp.zero_apply,add_zero,← he] using primeEffective D.A Q)
  have hv : C.u ∈ van D.A.val := by
    apply (atPrime hx C.divu.1).mpr
    have h := C.divu.2 D.A
    have he : ord D.A C.u = 1 := by
      simpa [Prime.divisor,avoidsAt C.avoids.2 (axes C).2] using h.symm
    exact he.ge
  obtain ⟨u,hu,he⟩ := vanOfPrime hx (axes C).2 hr hv
  exact ⟨u,he,by rw [← RingHom.mem_ker,G.ker];exact hu⟩

theorem tZero (C : Crossing D) (ν : Normalization D.S Z) :
    RestrictsFunction ν.ι C.t 0 := by
  apply (restrictZeroIff D.dlt.1.2.1.1 ν C.divt.1).mpr
  have h := C.divt.2 D.S
  have he : ord D.S C.t = 1 := by
    simpa [Prime.divisor,avoidsAt C.avoids.1 (axes C).1] using h.symm
  exact he.ge

namespace InitialMap
variable (a : InitialMap C R p)
include a

theorem point : ∃ y, p.f y = C.x ∧ (R.E 0).val ⤳ y := by
  have := isProper_of_isProjectiveMorphism _ p.projective.1
  have h : C.x ∈ p.f '' (R.E 0).locus := by
    rw [Prime.locus,← p.f.isClosedMap.closure_image_eq_of_continuous p.f.continuous,
      Set.image_singleton,a.zero]
    exact (axes C).1.mem_closure
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,he,specializes_iff_mem_closure.mpr hy⟩

theorem vanish {g : X.F} {y : R.Y.S} (hy : (R.E 0).val ⤳ y)
    (hr : Reg y (p.pull g)) (h : RestrictsFunction ν.ι g 0) : p.pull g ∈ van y := by
  apply vanOfPrime a.normal hy hr
  by_cases hg : g = 0
  · rw [hg,map_zero]; exact zero_mem _
  apply (atPrime a.normal ((map_ne_zero _).mpr hg)).mpr
  rw [ord,Resolution.ord_pull p D.dlt.1.2.1.1 _ (by rw [a.zero,D.S.property]),a.zero]
  exact (restrictZeroIff D.dlt.1.2.1.1 ν hg).mp h

theorem remove (G : Cut C) {y : R.Y.S} (he : p.f y = C.x) (hy : (R.E 0).val ⤳ y)
    {f : X.F} (hr : Reg y (p.pull f)) {s u : Z.F}
    (hf : RestrictsFunction ν.ι f s) (hu : RestrictsFunction ν.ι C.u u) (hu' : u ≠ 0)
    (n : ℕ) (g : X.F) (hg : Reg C.x g) (h : RestrictsFunction ν.ι g (s*u^n)) :
    ∃ v : X.F, Reg C.x v ∧ RestrictsFunction ν.ι v s := by
  induction n generalizing g with
  | zero => exact ⟨g,hg,by simpa using h⟩
  | succ n ih =>
    obtain ⟨d,hd⟩ := hg
    have hg' := residue p he (show G.reduces g (G.res d) from ⟨d,hd,rfl⟩)
    have hz := vanishMul hr (vanishPow ((residue p he (uZero G)).2.mpr rfl) n)
    have hd' : RestrictsFunction ν.ι (g - f*C.u^(n+1)) 0 := by
      simpa using restrictSub h (restrictMul hf (restrictPow hu (n+1)))
    have hh := a.vanish hy (g := g - f*C.u^(n+1)) (by
      rw [map_sub,map_mul,map_pow]
      exact (InitialForm.germs y).sub_mem hg'.1 (regular hz)) hd'
    rw [map_sub,map_mul,map_pow] at hh
    have h0 : G.reduces g 0 :=
      ⟨d,hd,hg'.2.mp (by simpa only [sub_add_cancel] using add_mem hh hz)⟩
    obtain ⟨l,v,hl,hv,rfl⟩ := PencilExpansion.split h0
    obtain ⟨b,hb⟩ := restrictOfReg ν (special (axes C).1 hl)
    obtain ⟨c,hc⟩ := restrictOfReg ν (special (axes C).1 hv)
    have eq := restrictUnique h (restrictAdd (restrictMul hb (tZero C ν)) (restrictMul hc hu))
    rw [pow_succ,← mul_assoc,mul_zero,zero_add] at eq
    exact ih v hv ((mul_right_cancel₀ hu' eq).symm ▸ hc)

theorem regular (A : Polar B C) (hi : i.val = 0) {y : R.Y.S}
    (he : p.f y = C.x) (hy : (R.E 0).val ⤳ y)
    {n : ℤ} {f : X.F} (hf : B.move D f ∈ Sections (n • A.P)) :
    Reg y (p.pull f) := by
  apply regOfLocal a.normal
  by_cases h : f = 0
  · exact .inl (by rw [h,map_zero])
  refine .inr fun P hP => ?_
  have h0 : i.castSucc = 0 := Fin.ext hi
  have h₁ : i.succ.val = 1 := by simp [hi]
  have hk : Kept R i P := by
    intro j hj
    have hle : j.val ≤ 1 := not_lt.mp fun hlt => Set.disjoint_left.mp
      (R.apart 0 j hlt) hy.mem_closure (by rw [hj];exact hP.mem_closure)
    apply or_iff_not_imp_left.mpr
    intro hne
    rw [h0] at hne
    have hz : (0 : Fin (m+1)).val = 0 := rfl
    exact Fin.ext (by omega)
  obtain ⟨Q,hE,hN,_,hv⟩ := B.forth P hk
  have ho := sectionAtPrime hf ((map_ne_zero _).mpr h) Q
  have hz : A.P Q = 0 := by
    by_cases hE' : B.E = Q
    · exact hE' ▸ (A.avoids a).1
    by_cases hN' : B.N = Q
    · exact hN' ▸ (A.avoids a).2.2.1
    have hP' : P ∉ Set.range R.E := by
      rintro ⟨j,hj⟩
      rcases hk _ hj with rfl | rfl
      · exact hE' (hE.mp hj)
      exact hN' (hN.mp hj)
    obtain ⟨L,hL,hL',hl,hv'⟩ := a.outside P hP'
    rw [A.old a hE' hN' hL hL' (fun t => (B.liftValue a _ _ hv t).trans (hv' t)) |>.1]
    exact avoidsAt C.avoids.1 (by rw [← he,← hl]; exact hP.map p.f.continuous)
  simpa only [B.liftValue a _ _ hv,Finsupp.smul_apply,hz,smul_zero,Finsupp.zero_apply] using ho

end InitialMap
end BCHM.Comparison.WallChart
end
