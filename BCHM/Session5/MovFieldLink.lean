module

public import BCHM.Session5.MovFieldPairs
public import BCHM.Session5.MovPolar
import BCHM.Session1.BBSlope
import BCHM.Session1.BBRegularFrame
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! A section of degree below the specified order on a parametrized
curve has zero value at the other endpoint if its jet vanishes at the
first endpoint. The order is measured on the fixed original variety. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.FieldJet
open Session1.Loss
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars stalkScalar residueScalar
variable {K : Subfield k} {L : IntermediateField K X.F}

open Session1 MovingJet IsLocalRing
variable {T : Variety k} {D : Divisor T}

lemma generatingUnit (z : T.S) (hf : LocalEquation D z 1) (b : T.S.presheaf.stalk z)
    (hb : IsUnit b) :
    GeneratesAt D 1 (algebraMap _ T.S.functionField b) z := by
  let s := algebraMap _ T.S.functionField b
  have hs : s ≠ 0 := (hb.map (algebraMap _ T.S.functionField)).ne_zero
  obtain ⟨V,hV,_,he⟩ := BB.equationOfOrder (0 : Divisor T) z s hs
    (fun P hp => by
      have h := hb.map (T.S.presheaf.stalkSpecializes hp).hom
      have h' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (T.S.presheaf.stalkSpecializes_comp (genericPoint_specializes P.val) hp)) b
      unfold s
      rw [ord,← show algebraMap _ T.S.functionField
        (T.S.presheaf.stalkSpecializes hp b) = algebraMap _ T.S.functionField b from h',
        Scheme.ord_algebraMap_eq_zero_of_isUnit h]
      simp)
  obtain ⟨U,hU,_,hD⟩ := hf
  refine ⟨hs,U ⊓ V,⟨hU,hV⟩,fun P hp => ?_⟩
  have h := he P hp.2
  rw [Finsupp.zero_apply] at h
  change (ord P s : ℝ) + ↑(1:ℕ) * D P = 0
  rw [← h,hD P hp.1]
  simp [ord]

lemma restrictOrder [IsAlgClosed k] (ht : IsNormal T.S) (hd : Cartier D)
    (C : Curve T) {x y : T.S} (hx : Meets C x) (hy : Meets C y)
    (hc : IsClosed ({x} : Set T.S)) (hf : LocalEquation D x 1) (hg : LocalEquation D y 1)
    (s : T.F) (hs : IsSection D ⊤ 1 s) {m : ℕ}
    (a : T.S.presheaf.stalk x) (ha : a ∈ maximalIdeal _ ^ m)
    (he : algebraMap _ T.S.functionField a = s)
    (b : T.S.presheaf.stalk y) (hb : IsUnit b)
    (he' : algebraMap _ T.S.functionField b = s) : (m : ℝ) ≤ degree C D := by
  have hs' : GeneratesAt D 1 s (C.f (genericPoint C.T.S)) := by
    obtain ⟨p,rfl⟩ := hy
    obtain ⟨h,U,hu,h'⟩ := he' ▸ generatingUnit (C.f p) hg b hb
    exact ⟨h,U,((genericPoint_specializes p).map C.f.continuous).mem_open U.isOpen hu,h'⟩
  obtain ⟨m',hm'⟩ := orderExists C hc
  have hp := orderPos C hc hx hm'
  obtain ⟨w,rfl,hw⟩ := hm'
  have hbranch : BB.BranchOrder C x 1 w := by
    intro P hP
    have he := not_not.mp fun h => hP ((hw P).1 h)
    refine ⟨he,?_⟩
    rw [pow_one,Ideal.map_le_iff_le_comap]
    exact ((hw P).2 he).1
  have h := BB.restrictJet ht hd hs'.1 hs x 1 hf 1 m a (by rwa [one_mul])
    (by rwa [mul_one]) C hs' w hbranch
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hp)).trans h

def LinkSections (a : Modification T X) (D : Divisor T)
    {ι : Type u} [Fintype ι] (v : ι → L) :=
  ∀ c : ι → k, IsSection D ⊤ 1 (a.pull (∑ i, c i • (v i).val))

lemma linkOfCurve [IsAlgClosed k] (a : Modification T X) (ht : IsNormal T.S)
    (hd : Cartier D) (C : Curve T) {m : ℕ} (hm : degree C D < m)
    {x y : T.S} (hx : Meets C x) (hy : Meets C y)
    (hc : IsClosed ({x} : Set T.S)) (hf : LocalEquation D x 1) (hg : LocalEquation D y 1)
    (A : At L (a.f x)) (B : At L (a.f y))
    {ι : Type u} [Fintype ι] (v : ι → L) (hv : LinkSections a D v) :
    Link A.value B.value v m := by
  intro c hc'
  by_contra h
  let b := ∑ i, c i • B.lift (v i)
  have hu : IsUnit b := notMem_maximalIdeal.mp (fun h' =>
    h ((B.evaluate_spec c v).symm.trans ((B.ker b).mpr h')))
  apply hm.not_ge
  have hl := A.high c v hc'
  refine restrictOrder ht hd C hx hy hc hf hg _ (hv c)
    (a.f.stalkMap x (∑ i, c i • A.lift (v i))) ?_ ?_ (a.f.stalkMap y b) (hu.map (a.f.stalkMap y).hom) ?_
  · refine (show Ideal.map (a.f.stalkMap x).hom
        (maximalIdeal (X.S.presheaf.stalk (a.f x)) ^ m) ≤ maximalIdeal _ ^ m from ?_)
      (Ideal.mem_map_of_mem _ hl)
    rw [Ideal.map_pow]
    apply Ideal.pow_right_mono
    exact Ideal.map_le_iff_le_comap.mpr fun u hh hu =>
      hh ((isUnit_map_iff (a.f.stalkMap x).hom u).mp hu)
  · exact (a.pull_stalk _ _).trans (congrArg a.pull (A.evaluate c v))
  exact (a.pull_stalk _ _).trans (congrArg a.pull (B.evaluate c v))

end BCHM.NV.FieldJet
end

