module
public import BCHM.Session2.SectorSystems
import BCHM.Session2.WallVary
import BCHM.Session2.WallVaryLift
import BCHM.Session2.Sections
import BCHM.Session2.WallCoefficients
import BCHM.Session2.WallAffine
import BCHM.Divisors

/-! At the end of the sequence the adjusted polarization differs from
the total by a divisor before the central axis. Even the previous label
at the central axis has zero correction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallChart Session1
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {m n : ℕ} {F : Fan m} {C : Crossing D} {R U : FanModel F W} {q : Modification R.Y X}
  {L : Divisor U.Y} {G : Cut C} {S : Side C D.S} {w i : Fin m}


def correction (F : Fan m) (w : Fin m) (E : Fin (m+1) → Prime X) : Divisor X :=
  factor F w (Fin.last m) • left F E w.castSucc

variable (U)
theorem adjustedLast (w : Fin m) :
    adjusted F w U.E (Fin.last m) = U.total + correction F w U.E := by
  have he := FanBase.part_left F U.E (Fin.last m)
  have hr : right F U.E (Fin.last m) = 0 := by
    simp [right,not_lt.mpr (Fin.le_last _)]
  rw [FanBase.part,hr,F.last] at he
  have he' : left F U.E (Fin.last m) = U.total :=
    sub_eq_zero.mp (by simpa [FanModel.total,FanBase.first] using he.symm)
  rw [adjusted,he',correction]

theorem offCorrection (w : Fin m) {P : Prime U.Y} (h : P ∉ Set.range U.E) :
    correction F w U.E P = 0 := by
  have ht (l) : U.E l ≠ P := fun he => h ⟨l,he⟩
  rw [correction,Finsupp.smul_apply,left,Finsupp.finsetSum_apply,Finset.sum_eq_zero,smul_zero]
  intro j _
  split <;> simp [Prime.divisor,ht]

theorem correctionAt {l : Fin (m+1)} (hl : w.castSucc ≤ l) :
    correction F w U.E (U.E l) = 0 := by
  rw [correction,Finsupp.smul_apply,leftAt,if_neg hl.not_gt,smul_zero]

theorem indexCorrection (w : Fin m) : QCartier (correction F w U.E) := by
  apply U.fac
  intro P
  choose a ha using fun j => primeIntegral (U.E j) P
  refine ⟨(factor F w (Fin.last m) : ℤ) *
    ∑ j, if j < w.castSucc then det (F.v j) (F.v w.castSucc) * a j else 0,?_⟩
  simp [correction,left,Finsupp.finsetSum_apply,apply_ite (fun D : Divisor U.Y => D P),
    nsmul_eq_mul,zsmul_eq_mul,ha,apply_ite (fun x : ℤ => (x : ℝ))]

theorem disjointCorrection (hi : w.succ ≤ i.castSucc) {x : U.Y.S}
    (hx : x ∈ (U.E i.castSucc).locus) : x ∉ support (correction F w U.E) := by
  intro h
  obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp h
  have hz := Finsupp.mem_support_iff.mp hP
  obtain ⟨l,rfl⟩ := of_not_not (fun he => hz (offCorrection U w he))
  have hl : l < w.castSucc := lt_of_not_ge (fun h => hz (correctionAt U h))
  have hw : w.succ.val = w.castSucc.val + 1 := rfl
  exact Set.disjoint_left.mp (U.apart l i.castSucc (by omega)) hxP hx

end BCHM.Comparison.Sector
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R U : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p i} {ν : Normalization (R.E i.castSucc) Y}
  {μ : Normalization (U.E i.castSucc) Z} {L : Divisor U.Y}


open Sector
variable {w : Fin m}

theorem OldFrame.suffixAdjacent (a : InitialMap C R p) (tr : Tracks R U) (hl : OldFrame C U L)
    (hi : w.succ ≤ i.castSucc) {n l : ℕ} {f : X.F} (hf : f ≠ 0)
    (hs : image U D f ∈ Sections (l • (C.h • Sector.polar F w U.E i + n • (L + correction F w U.E)))) :
    (∀ P, P ≠ D.S → P ≠ D.A → 0 ≤ (ord P f : ℝ) + (((l*n:ℕ):ℤ) • C.P) P) ∧
      0 ≤ ord (R.E i.castSucc) (p.pull f) ∧ 0 ≤ ord (R.E i.succ) (p.pull f) ∧
      ∀ j : Fin m, j.succ = i.castSucc → -((l*C.h:ℕ):ℤ) ≤ ord (R.E j.castSucc) (p.pull f) := by
  have hoff (P) (hp : P ∉ Set.range U.E) :
      (l • (C.h • Sector.polar F w U.E i + n • (L + correction F w U.E))) P = (((l*n:ℕ):ℤ) • L) P := by
    rw [natCast_zsmul,mul_smul]
    simp [polarOff U w i hp,offCorrection U w hp]
  obtain ⟨h,hh⟩ := (hl.test a tr hoff hf).mp hs
  have hle : i.castSucc ≤ i.succ := Nat.le_succ _
  have hw : w.castSucc ≤ i.castSucc := (show w.castSucc < w.succ from Fin.castSucc_lt_succ).le.trans hi
  refine ⟨h,?_,?_,fun j hj => ?_⟩
  · have h' := hh i.castSucc
    simp only [Finsupp.smul_apply,Finsupp.add_apply,polarAt U i hw,correctionAt U hw,wallZero U i _ le_rfl hle,
      hl.zero a tr,smul_zero,add_zero] at h'
    exact_mod_cast h'
  · have h' := hh i.succ
    simp only [Finsupp.smul_apply,Finsupp.add_apply,polarAt U i (hw.trans hle),correctionAt U (hw.trans hle),wallZero U i _ hle le_rfl,
      hl.zero a tr,smul_zero,add_zero] at h'
    exact_mod_cast h'
  have hj' : w.castSucc ≤ j.castSucc := by
    rw [← hj] at hi
    exact Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mp hi)
  have h' := hh j.castSucc
  simp only [Finsupp.smul_apply,Finsupp.add_apply,polarAt U i hj',correctionAt U hj',wallBefore U i j hj,hl.zero a tr,
    smul_zero,add_zero,nsmul_eq_mul,mul_one] at h'
  exact_mod_cast neg_le_iff_add_nonneg.mpr h'

theorem Joint.Coordinates.suffixAbove [IsAlgClosed k] (A : Coordinates G T ν)
    (hi : w.succ ≤ i.castSucc) (hc : Retained C) (hg : G.Valid) {j : Fin m} (hj : j.succ = i.castSucc)
    (tr : Tracks R U) (hl : OldFrame C U L) {σ : Y.F ≃+* Z.F}
    (hσ : ∀ f s, RestrictsFunction ν.ι (p.pull f) s → RestrictsFunction μ.ι (image U D f) (σ s))
    (n : ℕ) :
    WallCompare.Upper μ σ A.e (C.h • Sector.polar F w U.E i + n • (L + correction F w U.E)) (C.h • A.U.Zᵢ.divisor+n • A.H) := by
  intro l s t _ hs ht ht0
  obtain ⟨f,rfl⟩ := (image U D).surjective s
  have hf := (map_ne_zero _).mp (nonzeroSource ht ((map_ne_zero _).mpr ht0))
  obtain ⟨h,he,hn,hp⟩ := hl.suffixAdjacent T.start tr hi hf hs
  obtain ⟨u,hu,hs'⟩ := A.fullUpper hc hg hj ((l*n:ℕ):ℤ) ((l*C.h:ℕ):ℤ) 0 f h he
    (by simpa using hn) (hp j hj)
  have heq := σ.injective (restrictUnique ht (hσ _ _ hu))
  rw [heq,smul_add,← mul_smul,← mul_smul,add_comm]
  simpa only [natCast_zsmul,zero_smul,add_zero] using hs'

end BCHM.Comparison.WallChart
end
