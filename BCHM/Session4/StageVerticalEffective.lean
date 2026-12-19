module

public import BCHM.BasePointFreeStages
import BCHM.Session4.PointDegrees
import BCHM.Session1.SystemsTwists
import BCHM.Session2.Shifts

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Comparison
variable {k : Type u} [Field k] {X Y : Variety k}

theorem verticalDivisorCorrection [IsAffine Y.S] (f : X.S ⟶ Y.S)
    (hf : Function.Surjective f) (hx : IsNormal X.S) (D : Divisor X)
    (hv : ∀ P ∈ D.support, f P.val ≠ genericPoint Y.S) :
    ∃ (J : Divisor X) (t : X.F), Principal J t ∧ D ≤ J ∧
      ∀ P : Prime X, f P.val = genericPoint Y.S → J P = 0 := by
  let C := ⋃ P ∈ D.support, closure ({f P.val} : Set Y.S)
  have hC : IsClosed C := isClosed_biUnion_finset (fun _ _ => isClosed_closure)
  have hη : genericPoint Y.S ∉ C := by
    intro hη
    obtain ⟨P,hP,hpre⟩ := Set.mem_iUnion₂.mp hη
    exact hv P hP
      (((specializes_iff_mem_closure.mpr hpre).antisymm (genericPoint_specializes _)).eq)
  obtain ⟨_,⟨_,⟨r,rfl⟩,rfl⟩,hrη,hr⟩ :=
    (isBasis_basicOpen Y.S).exists_subset_of_mem_open hη hC.isOpen_compl
  have hrne : r ≠ 0 := fun he => by
    rw [he,Scheme.basicOpen_zero] at hrη
    exact hrη
  let : Surjective f := ⟨hf⟩
  let : IsDominant f := ⟨hf.denseRange⟩
  let : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have := X.compact
  have : QuasiCompact f := quasiCompact_of_compactSpace _
  let s := f.appTop r
  have hs : s ≠ 0 := fun he =>
    hrne (f.app_injective ⊤ (he.trans (map_zero _).symm))
  letI : Nonempty (⊤ : X.S.Opens) := ⟨⟨genericPoint X.S,trivial⟩⟩
  let t := X.S.germToFunctionField ⊤ s
  have ht : t ≠ 0 := fun he =>
    hs (X.S.germToFunctionField_injective ⊤ (he.trans (map_zero _).symm))
  obtain ⟨B,hB,_⟩ := principalExists t ht
  obtain ⟨hBpos,hBsupp⟩ := principalSectionVanishing hx s hs hB
  have hsub : support D ⊆ support B := by
    intro x hx'
    obtain ⟨P,hP,hx'⟩ := Set.mem_iUnion₂.mp hx'
    apply hBsupp
    change x ∉ X.S.basicOpen s
    rw [← Scheme.preimage_basicOpen_top f r]
    rintro hxr
    have hcl : f x ∈ closure ({f P.val} : Set Y.S) :=
      ((specializes_iff_mem_closure.mpr hx').map f.continuous).mem_closure
    exact hr hxr (Set.mem_iUnion₂.mpr ⟨P,hP,hcl⟩)
  obtain ⟨n,_,hn⟩ := orderBound hBpos hsub
  refine ⟨n • B,t^n,principalPow hB n,hn,fun P hP => ?_⟩
  have hp : P.val ∈ X.S.basicOpen s := by
    rw [← Scheme.preimage_basicOpen_top f r]
    change f P.val ∈ Y.S.basicOpen r
    rwa [hP]
  have hu := (X.S.mem_basicOpen_top s P.val).mp hp
  have hz : ord P t = 0 := by
    rw [show t = X.S.germToFunctionField ⊤ s from rfl,ord,
      ← X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top P.val)]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit hu
  rw [Finsupp.smul_apply,hB.2,hz,Int.cast_zero,smul_zero]

theorem verticalDivisorBoundByPrincipal [IsAffine Y.S] (f : X.S ⟶ Y.S)
    (hf : Function.Surjective f) (hx : IsNormal X.S) (D : Divisor X)
    (hv : ∀ P ∈ D.support, f P.val ≠ genericPoint Y.S) :
    ∃ (J : Divisor X) (t : X.F), Principal J t ∧ D ≤ J := by
  obtain ⟨J,t,hJ,hle,_⟩ := verticalDivisorCorrection f hf hx D hv
  exact ⟨J,t,hJ,hle⟩

/-- A rational section with no horizontal pole may be extended by a
principal correction supported over a proper closed subset of the base. -/
theorem clearHorizontalSection [IsAffine Y.S] (f : X.S ⟶ Y.S)
    (hf : Function.Surjective f) (hx : IsNormal X.S) {D : Divisor X} {s : X.F}
    (hs : s ≠ 0) (hn : ∀ P : Prime X, f P.val = genericPoint Y.S →
      0 ≤ (ord P s : ℝ) + D P) :
    ∃ (t : X.F) (G : Divisor X), t ≠ 0 ∧ IsSection D ⊤ 1 t ∧
      Principal (G-D) t ∧ ∀ P : Prime X, f P.val = genericPoint Y.S →
        G P = (ord P s : ℝ) + D P := by
  obtain ⟨A,hA,_⟩ := principalExists s hs
  let B := (D+A).mapRange (fun a => max 0 (-a)) (by simp)
  have hB (P : Prime X) (hP : P ∈ B.support) : f P.val ≠ genericPoint Y.S := by
    intro he
    apply Finsupp.mem_support_iff.mp hP
    have hnn := hn P he
    simp only [B,Finsupp.mapRange_apply,Finsupp.add_apply,hA.2]
    exact max_eq_left (by linarith only [hnn])
  obtain ⟨J,z,hJ,hDJ,hJ0⟩ := verticalDivisorCorrection f hf hx B hB
  let t := s*z
  let G := D+A+J
  have ht : t ≠ 0 := mul_ne_zero hs hJ.1
  have hG : Principal (G-D) t := by
    rw [show G-D = A+J by dsimp [G]; abel]
    exact principalMul hA hJ
  have hG0 (P : Prime X) : 0 ≤ G P := by
    change 0 ≤ ((D+A)+J) P
    rw [Finsupp.add_apply]
    have hh : -((D+A) P) ≤ J P :=
      (le_max_right (0:ℝ) (-((D+A) P))).trans (hDJ P)
    linarith
  refine ⟨t,G,ht,(unroundedSectionTest _ _ _ _ ht).mpr (fun P _ => ?_),hG,fun P hP => ?_⟩
  · have he := hG.2 P
    rw [Finsupp.sub_apply] at he
    simpa only [Nat.cast_one,one_mul,← he,sub_add_cancel] using hG0 P
  · change (D+A+J) P = _
    rw [Finsupp.add_apply,Finsupp.add_apply,hJ0 P hP,add_zero,hA.2,add_comm]

/-- A negative divisor whose support has proper image admits an effective
representative over an affine base. -/
theorem effectiveVerticalNegative [IsAffine Y.S] (f : X.S ⟶ Y.S)
    (hf : Function.Surjective f) (hx : IsNormal X.S) (D : Divisor X)
    (hv : ∀ P ∈ D.support, f P.val ≠ genericPoint Y.S) :
    ∃ M, 0 ≤ M ∧ QLin (-D) M := by
  obtain ⟨J,t,hJ,hDJ⟩ := verticalDivisorBoundByPrincipal f hf hx D hv
  refine ⟨J-D,sub_nonneg.mpr hDJ,1,one_pos,t⁻¹,?_⟩
  rw [one_smul,one_smul,show -D-(J-D) = -J by abel]
  simpa using principalZPow hJ (-1)

end BCHM.BPF
end
