module

public import BCHM.Session4.StagePatchSection

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {X Y T S R : Scheme.{u}}
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace PatchSection
variable {P : Line X} {Q : Line Y} {i : R ⟶ X} {g : R ⟶ Y}
    {n : ℕ} {a : T ⟶ R} {b : T ⟶ X} {d : T ⟶ Y}

theorem matchesPull {s : ∀ j, Γ(T,P.window (a ≫ i) j)} :
    (P.pull i).Matches a n s ↔ P.Matches (a ≫ i) n s := by
  constructor
  · intro h j l y hj hl
    erw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply,
      Scheme.Hom.germ_stalkMap_apply i _ (a y)]
    exact h j l y hj hl
  · intro h j l y hj hl
    have he := h j l y hj hl
    erw [Scheme.Hom.stalkMap_comp,CommRingCat.comp_apply,
      Scheme.Hom.germ_stalkMap_apply i _ (a y)] at he
    exact he

theorem move (C : BranchComparison (P.pull i) (Q.pull g)) (a : T ⟶ R)
    (hb : a ≫ i = b) (hd : a ≫ g = d) (s : PatchSection P b n) :
    ∃ t : PatchSection Q d n,
      (∀ (j : Q.I) (l : P.I) (x : T) (hj : d x ∈ Q.V j) (hl : b x ∈ P.V l),
        t.value j x hj = s.value l x hl * (a.stalkMap x
          (C.ratio j l (a x) (by change g (a x) ∈ Q.V j; rw [← Scheme.Hom.comp_apply,hd]; exact hj)
            (by change i (a x) ∈ P.V l; rw [← Scheme.Hom.comp_apply,hb]; exact hl)))^n) ∧
      ∀ x, s.NonzeroAt x → t.NonzeroAt x := by
  subst b d
  obtain ⟨t,ht,he⟩ := C.transfer (matchesPull.mpr s.matching)
  refine ⟨⟨t,matchesPull.mp ht⟩,he,?_⟩
  rintro x ⟨l,hl,hu⟩
  obtain ⟨j,hj⟩ := BranchComparison.chart Q ((a ≫ g) x)
  refine ⟨j,hj,?_⟩
  unfold value
  dsimp only
  erw [he j l x hj hl]
  exact hu.mul (((C.ratio_unit j l (a x) hj hl).map (a.stalkMap x).hom).pow _)

/-- A section on the branch in either frame can be extended in the other
frame and then converted back, retaining all values on the test scheme. -/
theorem moveExtend (C : BranchComparison (P.pull i) (Q.pull g))
    (E : BranchComparison (Q.pull g) (P.pull i))
    (hCE : ∀ j l y hj hl, C.ratio j l y hj hl * E.ratio l j y hl hj = 1)
    (a : T ⟶ R) (s : PatchSection P (a ≫ i) n)
    (ext : ∀ t : PatchSection Q (a ≫ g) n, ∃ (r : ℕ) (u : PatchSection Q g (n*r)),
      0 < r ∧ u.pull a rfl = t.power r ∧
      ∀ z y, g (a z) = g y → t.NonzeroAt z → u.NonzeroAt y) :
    ∃ (r : ℕ) (v : PatchSection P i (n*r)), 0 < r ∧ v.pull a rfl = s.power r ∧
      ∀ z y, g (a z) = g y → s.NonzeroAt z → v.NonzeroAt y := by
  obtain ⟨t,ht,htn⟩ := move C a rfl rfl s
  obtain ⟨r,u,hr,hu,hun⟩ := ext t
  obtain ⟨v,hv,hvn⟩ := move E (𝟙 R) (Category.id_comp g) (Category.id_comp i) u
  refine ⟨r,v,hr,?_,fun z y h hy => hvn y (hun z y h (htn z hy))⟩
  apply PatchSection.ext
  intro l x hl
  obtain ⟨j,hj⟩ := BranchComparison.chart Q (g (a x))
  have h := congrArg (fun w : PatchSection Q (a ≫ g) (n*r) => w.value j x hj) hu
  rw [value_pull,value_power,ht j l x hj hl] at h
  rw [value_pull,value_power,hv l j (a x) hl hj,Scheme.Hom.stalkMap_id]
  erw [map_mul,h,map_pow,mul_pow,← pow_mul,mul_assoc,← mul_pow,← map_mul,hCE,map_one,one_pow,mul_one]

theorem moveZero (C : BranchComparison (P.pull i) (Q.pull g))
    (a : T ⟶ R) (s : PatchSection P i n)
    (hs : s.pull a rfl = zero P (a ≫ i) n) :
    ∃ t : PatchSection Q g n, t.pull a rfl = zero Q (a ≫ g) n ∧
      ∀ x, s.NonzeroAt x → t.NonzeroAt x := by
  obtain ⟨t,ht,htn⟩ := move C (𝟙 R) (Category.id_comp i) (Category.id_comp g) s
  refine ⟨t,?_,htn⟩
  · apply ext
    intro j x hj
    obtain ⟨l,hl⟩ := BranchComparison.chart P (i (a x))
    have h := congrArg (fun w : PatchSection P (a ≫ i) n => w.value l x hl) hs
    rw [value_pull,value_zero] at h
    rw [value_pull,value_zero,ht j l (a x) hj hl,map_mul,h,zero_mul]

end PatchSection
end BCHM.BPF
end
