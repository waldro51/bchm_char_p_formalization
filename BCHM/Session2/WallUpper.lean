module

public import BCHM.Session2.WallFirst
import BCHM.Session2.InitialForm
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Comparing the affine chart at the first step to the old target. The
denominator can only create a pole along the marked cut. The local order
at its neighbour on the fan rules this out. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R : FanModel F W} {p : Modification R.Y X}
  {B : View R i Y} {S : Side C D.S} {G : Cut C}

theorem clear (A : Polar B C) (a : InitialMap C R p) (hi : i.val = 0)
    {n : ℤ} {f : X.F} (hf : B.move D f ∈ Sections (n • A.P)) :
    ∃ l : ℕ, f*C.u^l ∈ Sections (Weight C n (l:ℤ)) := by
  by_cases hz : f = 0
  · exact ⟨0,fun _ => .inl (by rw [hz,zero_mul])⟩
  obtain ⟨l,hl⟩ := exists_nat_ge (-((ord D.A f : ℝ) + (n • C.P) D.A))
  have hs : 0 ≤ ord D.S f := by
    have h := sectionAtPrime hf ((map_ne_zero _).mpr hz) B.E
    rw [B.leftValue a,show i.castSucc = 0 from Fin.ext hi,ord,
      Resolution.ord_pull p D.dlt.1.2.1.1 _ (by rw [a.zero,D.S.property]),a.zero,
      Finsupp.smul_apply,(A.avoids a).1,smul_zero,add_zero] at h
    exact_mod_cast h
  have hh (P : Prime X) : 0 ≤ (ord P f : ℝ) + (n • C.P) P + l * D.A.divisor P := by
    by_cases hA : P = D.A
    · rw [hA]
      simpa [Prime.divisor] using (neg_le_iff_add_nonneg'.mp hl)
    have hA' : D.A.divisor P = 0 := by simp [Prime.divisor,Ne.symm hA]
    rw [hA',mul_zero,add_zero]
    by_cases hS : P = D.S
    · rw [hS,Finsupp.smul_apply,avoidsAt C.avoids.1 (axes C).1,smul_zero,add_zero]
      exact_mod_cast hs
    obtain ⟨Q,hE,hN,hv⟩ := B.oldPrime a P hS hA
    have h := sectionAtPrime hf ((map_ne_zero _).mpr hz) Q
    rw [hv,Finsupp.smul_apply,(A.old a hE hN hS hA hv).1] at h
    exact h
  refine ⟨l,fun _ => .inr fun P _ => ?_⟩
  have hu := C.divu.2 P
  rw [Finsupp.sub_apply] at hu
  rw [Weight,Finsupp.add_apply,Finsupp.smul_apply (b := (l:ℤ)),zsmul_eq_mul,
    ord,Scheme.ord_mul hz (pow_ne_zero _ C.divu.1),Scheme.ord_pow]
  push_cast
  unfold ord at hu
  have h := hh P
  unfold ord at h
  rw [← hu]
  rw [Finsupp.smul_apply] at h
  change 0 ≤ _ + (n • C.P P + _) 
  linarith

structure Marked (S : Side C D.S) (G : Cut C) where
  valid : S.Valid
  E : Prime S.T
  ν : Normalization E G.G
  mark : OtherDivisor S 0 1 C.u E.divisor
  avoids : S.H E = 0
  compatible : ∀ (a : X.F) (b : G.G.F), G.reduces a b →
    ∃ c : S.U.F, RestrictsFunction S.ν.ι a c ∧ RestrictsFunction ν.ι (S.field c) b

theorem upper (A : Polar B C) (a : InitialMap C R p) (hi : i.val = 0)
    (M : Marked S G) {n : ℤ} {f : X.F} {s : S.U.F}
    (hf : B.move D f ∈ Sections (n • A.P)) (hs : RestrictsFunction S.ν.ι f s) :
    S.field s ∈ Sections (n • S.H) := by
  by_cases hz : S.field s = 0
  · exact fun _ => .inl hz
  obtain ⟨l,hl⟩ := clear A a hi hf
  obtain ⟨u,hu,hv⟩ := M.mark
  have hu' := (map_ne_zero S.field).mp hv.1
  have h₀ : S.field (s*u^l) ≠ 0 := by
    rw [map_mul,map_pow]
    exact mul_ne_zero hz (pow_ne_zero _ hv.1)
  obtain ⟨_,h⟩ := M.valid.2.2.2.2.2.2.2
  have hn := (h n l).1 (show S.field (s*u^l) ∈ S.image n l from
    ⟨_,⟨_,hl,restrictMul hs (restrictPow hu l)⟩,rfl⟩)
  refine fun _ => .inr fun L _ => ?_
  by_cases he : M.E = L
  · obtain ⟨y,hy,hE⟩ := a.point
    obtain ⟨v,⟨d,hd⟩,he'⟩ := a.remove G hy hE (a.regular A hi hy hE hf) hs hu hu'
      l _ (InitialForm.wtReg hl) (restrictMul hs (restrictPow hu l))
    obtain ⟨c,hc,hb⟩ := M.compatible v (G.res d) ⟨d,hd,rfl⟩
    rw [restrictUnique hc he'] at hb
    have hr : Reg M.E.val (S.field s) := by
      rw [← M.ν.generic]
      obtain ⟨u,hu,_⟩ := hb
      exact ⟨_,hu⟩
    rw [← he,Finsupp.smul_apply,M.avoids,smul_zero,add_zero]
    exact_mod_cast (Primitive.nonnegative hr (P := M.E) (specializes_refl _))
  have hQ := sectionAtPrime hn h₀ L
  have hE := hv.2 L
  have hr : M.E.divisor L = 0 := by simp [Prime.divisor,he]
  simp only [Side.weight,Finsupp.sub_apply,Finsupp.add_apply,hr,zero_smul,one_smul,zero_add] at hE
  rw [Side.weight,Finsupp.add_apply,Finsupp.smul_apply (b := (l:ℤ)),zsmul_eq_mul,
    map_mul,map_pow,ord,Scheme.ord_mul hz (pow_ne_zero _ hv.1),Scheme.ord_pow] at hQ
  push_cast at hQ
  unfold ord at hE ⊢
  rw [← hE] at hQ
  rw [Finsupp.smul_apply]
  change 0 ≤ _ + (n • S.H L + _) at hQ
  linarith

end BCHM.Comparison.WallChart
end
