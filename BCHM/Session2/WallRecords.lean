module

public import BCHM.Session2.WallValues
import BCHM.Session2.ResolutionPencilTransport
import BCHM.Session2.ResolutionStalk
import BCHM.Session2.Sections
import BCHM.Divisors
import Mathlib.Tactic.Linarith

/-! Global section tests in the rational frame of the old polarization.
Only the labelled valuations need separate bounds. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {R U : FanModel F W} {p : Modification R.Y X}

def image (U : FanModel F W) (D : TwoFloors X W) : X.F ≃+* U.Y.F :=
  D.f.pull.symm.trans U.f.pull

def OldFrame (C : Crossing D) (U : FanModel F W) (L : Divisor U.Y) : Prop :=
  Principal (U.total-L) (image U D C.t)

theorem oldFrame (C : Crossing D) (U : FanModel F W) : ∃ L, OldFrame C U L := by
  obtain ⟨M,hM,_⟩ := principalExists _ ((map_ne_zero (image U D)).mpr C.divt.1)
  exact ⟨U.total-M,by simpa [OldFrame] using hM⟩

theorem Match.orderImage (a : InitialMap C R p) {P : Prime R.Y} {Q : Prime U.Y}
    (h : Match R U P Q) (f : X.F) : ord Q (image U D f) = ord P (p.pull f) := by
  change ord Q (U.f.pull (D.f.pull.symm f)) = _
  rw [← h.valuation,← Resolution.pull_comp _ _ _ a.comm,RingEquiv.apply_symm_apply]

theorem jump (a : InitialMap C R p) (tr : Tracks R U) (hy : IsNormal U.Y.S) (j)
    (ν : Normalization (R.E j) Y) (μ : Normalization (U.E j) Z) :
    ∃ σ : Y.F ≃+* Z.F, ∀ f s, RestrictsFunction ν.ι (p.pull f) s →
      RestrictsFunction μ.ι (image U D f) (σ s) := by
  let e := p.pull.symm.trans (image U D)
  have he (f : X.F) : e (p.pull f) = image U D f := by simp [e]
  have ho (t : R.Y.F) : ord (R.E j) t = ord (U.E j) (e t) := by
    obtain ⟨f,rfl⟩ := p.pull.surjective t
    rw [he,(tr.basis j).orderImage a]
  obtain ⟨σ,hσ⟩ := PencilGraph.residues a.normal hy ν μ ho
  exact ⟨σ,fun f s hs => by rw [← he]; exact hσ _ _ hs⟩

namespace OldFrame
variable {L : Divisor U.Y}
  (a : InitialMap C R p) (tr : Tracks R U) (hl : OldFrame C U L)
include a tr hl in
theorem zero (j) : L (U.E j) = 0 := by
  have h := hl.2 (U.E j)
  rw [Finsupp.sub_apply,(tr.basis j).orderImage a,a.firstValue] at h
  simp only [FanModel.total,Finsupp.finsetSum_apply,Finsupp.smul_apply,Prime.divisor,
    Finsupp.single_apply,U.distinct.eq_iff,nsmul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Int.cast_natCast] at h
  linarith only [h]

include a hl in
theorem off {P : Prime R.Y} {Q : Prime U.Y} {V : Prime X}
    (h : Match R U P Q) (hp : P ∉ Set.range R.E)
    (hv : V ≠ D.S) (ho : ∀ f : X.F, ord P (p.pull f) = ord V f) : L Q = C.P V := by
  have hz : U.total Q = 0 := by
    rw [FanModel.total,Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hq : U.E j ≠ Q := fun e => hp ⟨j,(h.labels j).mpr e⟩
    simp [Prime.divisor,hq]
  have ht := hl.2 Q
  rw [Finsupp.sub_apply,hz,h.orderImage a,ho] at ht
  have h' := C.divt.2 V
  rw [Finsupp.sub_apply,show D.S.divisor V = 0 by simp [Prime.divisor,Ne.symm hv]] at h'
  linarith only [ht,h']

include a tr hl in
theorem test {A : Divisor U.Y} {l : ℤ}
    (hoff : ∀ P, P ∉ Set.range U.E → A P = (l • L) P)
    {f : X.F} (hf : f ≠ 0) : image U D f ∈ Sections A ↔
      (∀ P, P ≠ D.S → P ≠ D.A → 0 ≤ (ord P f : ℝ) + (l • C.P) P) ∧
      ∀ j, 0 ≤ (ord (R.E j) (p.pull f) : ℝ) + A (U.E j) := by
  have equiv {P : Prime R.Y} {Q : Prime U.Y} {V : Prime X}
      (h : Match R U P Q) (hp : P ∉ Set.range R.E)
      (hv : V ≠ D.S) (ho : ∀ f : X.F, ord P (p.pull f) = ord V f) :
      (ord Q (image U D f) : ℝ) + A Q = (ord V f : ℝ) + (l • C.P) V := by
    have hq : Q ∉ Set.range U.E := by
      rintro ⟨j,hj⟩
      exact hp ⟨j,(h.labels j).mpr hj⟩
    rw [h.orderImage a,ho,hoff _ hq,Finsupp.smul_apply,Finsupp.smul_apply,off a hl h hp hv ho]
  constructor
  · intro hs
    have hg := sectionAtPrime hs ((map_ne_zero _).mpr hf)
    constructor
    · intro V hv ha
      obtain ⟨P,hp,he⟩ := a.above V hv ha
      obtain ⟨Q,h⟩ := tr.forth P
      obtain ⟨V',_,_,he',ho⟩ := a.outside P hp
      have hv' : V' = V := Subtype.ext (he'.symm.trans he)
      subst V'
      rw [← equiv h hp hv ho]
      exact hg Q
    intro j
    rw [← (tr.basis j).orderImage a]
    exact hg _
  rintro ⟨hs,hj⟩ x
  refine .inr fun Q _ => ?_
  obtain ⟨P,h⟩ := tr.back Q
  by_cases hp : P ∈ Set.range R.E
  · obtain ⟨j,rfl⟩ := hp
    rw [h.orderImage a,← (h.labels j).mp rfl]
    exact hj j
  obtain ⟨V,hv,ha,_,ho⟩ := a.outside P hp
  rw [equiv h hp hv ho]
  exact hs V hv ha

end OldFrame

end BCHM.Comparison.WallChart
end
