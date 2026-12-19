module

public import BCHM.Session2.ResolutionPolar
public import BCHM.Session2.Sections
public import BCHM.Divisors
import BCHM.Session3.GStepsSupport
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Relative generation for the fan before running the ordered walls.
The exceptional part of a determinant divisor has two presentations
as the difference of effective divisors and pullbacks from the base.
Their effective parts are disjoint. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FanBase
variable {k : Type u} [Field k] {X Y Z W : Variety k} {m : ℕ}

private theorem detTrans (x y z : Ray) (h : 0 < det x y) (h' : 0 < det y z) :
    0 < det x z := by
  have hp : 0 < (y.1 : ℤ) := by
    by_contra! hy
    have hy' : y.1 = 0 := by omega
    simp [det, hy'] at h'
    exact (not_lt_of_ge (by positivity)) h'
  apply pos_of_mul_pos_right _ hp.le
  have he : (y.1 : ℤ) * det x z = x.1 * det y z + z.1 * det x y := by
    unfold det; ring
  have hx : 0 < (x.1 : ℤ) := by
    by_contra! hx
    have hx' : x.1 = 0 := by omega
    simp [det, hx'] at h
    exact (not_lt_of_ge (by positivity)) h
  rw [he]
  exact add_pos_of_pos_of_nonneg (mul_pos hx h') (mul_nonneg (by positivity) h.le)


theorem positive (F : Fan m) (i j : Fin (m+1)) (h : i < j) : 0 < det (F.v i) (F.v j) := by
  induction j using Fin.induction with
  | zero => exact ((Fin.zero_le i).not_gt h).elim
  | succ j ih =>
    have hle : i ≤ j.castSucc := Nat.le_of_lt_succ (show i.val < j.val+1 from h)
    rcases hle.eq_or_lt with rfl|hlt
    · rw [F.regular]; exact one_pos
    exact detTrans _ _ _ (ih hlt) (by rw [F.regular]; exact one_pos)

variable (F : Fan m) (E : Fin (m+1) → Prime Y)

def first : Divisor Y := ∑ i, (F.v i).1 • (E i).divisor
def second : Divisor Y := ∑ i, (F.v i).2 • (E i).divisor

def part (i : Fin (m+1)) : Divisor Y := right F E i - (F.v i).1 • second F E

theorem part_left (i : Fin (m+1)) :
    part F E i = left F E i - (F.v i).2 • first F E := by
  unfold part right left first second
  rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext P
  rcases lt_trichotomy i j with h|rfl|h
  · simp only [h,ite_true,ite_eq_right h.not_gt,Finsupp.sub_apply,Finsupp.zero_apply,
      Finsupp.smul_apply,zsmul_eq_mul,nsmul_eq_mul,det]
    push_cast
    ring
  · simp [nsmul_eq_mul]
    ring
  · simp only [h,ite_true,ite_eq_right h.not_gt,Finsupp.sub_apply,Finsupp.zero_apply,
      Finsupp.smul_apply,zsmul_eq_mul,nsmul_eq_mul,det]
    push_cast
    ring

theorem right_eff (i : Fin (m+1)) : 0 ≤ right F E i := by
  refine Finset.sum_nonneg fun j _ => ?_
  split
  next h => exact smul_nonneg (positive F i j h).le (primeEffective _)
  exact le_rfl

theorem left_eff (i : Fin (m+1)) : 0 ≤ left F E i := by
  refine Finset.sum_nonneg fun j _ => ?_
  split
  next h => exact smul_nonneg (positive F j i h).le (primeEffective _)
  exact le_rfl

theorem apart (hE : separated E) (i : Fin (m+1)) :
    Disjoint (support (left F E i)) (support (right F E i)) := by
  rw [Set.disjoint_left]
  intro y hl hr
  obtain ⟨L,hL,hyL⟩ := Set.mem_iUnion₂.mp hl
  obtain ⟨R,hR,hyR⟩ := Set.mem_iUnion₂.mp hr
  rw [Finsupp.mem_support_iff,left,Finsupp.finsetSum_apply] at hL
  rw [Finsupp.mem_support_iff,right,Finsupp.finsetSum_apply] at hR
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hL
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
  have hji : j < i := by by_contra he; simp [he] at hj
  have hil : i < l := by by_contra he; simp [he] at hl
  have he : E j = L := by by_contra he; simp [hji,Prime.divisor,he] at hj
  have he' : E l = R := by by_contra he; simp [hil,Prime.divisor,he] at hl
  rw [← he] at hyL
  rw [← he'] at hyR
  exact Set.disjoint_left.mp (hE j l (by omega)) hyL hyR

theorem nonpos (hE : separated E) (i : Fin (m+1)) : part F E i ≤ 0 := by
  intro P
  by_cases h : (right F E i) P = 0
  · have ht : 0 ≤ second F E := Finset.sum_nonneg fun j _ => smul_nonneg
      (Nat.zero_le _) (primeEffective _)
    have h' : 0 ≤ (F.v i).1 • second F E := smul_nonneg (Nat.zero_le _) ht
    simpa only [part,Finsupp.sub_apply,Finsupp.zero_apply,h,zero_sub,neg_nonpos] using h' P
  have he : (left F E i) P = 0 := Classical.byContradiction fun t =>
    Set.disjoint_left.mp (apart F E hE i) (Graphs.support_of_coeff t) (Graphs.support_of_coeff h)
  have ht : 0 ≤ first F E := Finset.sum_nonneg fun j _ => smul_nonneg
    (Nat.zero_le _) (primeEffective _)
  have h' : 0 ≤ (F.v i).2 • first F E := smul_nonneg (Nat.zero_le _) ht
  rw [part_left,Finsupp.sub_apply,he,zero_sub]
  exact neg_nonpos.mpr (h' P)

theorem off (P : Prime Y) (hP : P ∉ Set.range E) (i : Fin (m+1)) : part F E i P = 0 := by
  have he (j : Fin (m+1)) : E j ≠ P := fun h => hP ⟨j,h⟩
  simp [part,right,second,apply_ite,Prime.divisor,he]
  exact Finset.sum_eq_zero fun j _ => by split <;> simp [he]

theorem integral (i : Fin (m+1)) : IntegralDiv (part F E i) := by
  intro P
  choose z hz using fun j => primeIntegral (E j) P
  refine ⟨(∑ j, if i < j then det (F.v i) (F.v j)*z j else 0) -
    ((F.v i).1 : ℤ)*(∑ j, ((F.v j).2 : ℤ)*z j),?_⟩
  simp [part,right,second,apply_ite,nsmul_eq_mul,zsmul_eq_mul,hz]
  exact Finset.sum_congr rfl fun j _ => by split <;> simp [hz]

private theorem pullsScale (a : Modification Y X) {A : Divisor X} {L : Divisor Y}
    (h : PullsTo a A L) (d : ℕ) : PullsTo a (d • A) (d • L) := by
  have hz : PullsTo a 0 0 := fun _ => ⟨⊤,0,Fin.elim0,Fin.elim0,trivial,fun i => i.elim0,
    fun P _ => by simp,by simp⟩
  simpa only [zero_add,Nat.cast_smul_eq_nsmul] using pullbackLinear a _ _ _ _ hz h d

private theorem generator (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {A : Divisor X} {L R D : Divisor Y} (h : PullsTo a A L) {d : ℕ}
    (hc : Cartier (d • A)) (hD : D = R - L) (hr : 0 ≤ R)
    (V : X.S.affineOpens) (y : Y.S) (hv : a.f y ∈ V.1) (hs : y ∉ support R) :
    ∃ t, IsSection (d • D) (a.f ⁻¹ᵁ V.1) 1 t ∧ GeneratesAt (d • D) 1 t y := by
  obtain ⟨U,s,hu,hs0,he⟩ := hc (a.f y)
  obtain ⟨g,hg,hy'⟩ := V.property.exists_basicOpen_le ⟨_,hu⟩ hv
  let f := a.f.app V.1 g
  have hf : Y.S.basicOpen f = a.f ⁻¹ᵁ X.S.basicOpen g := (a.f.preimage_basicOpen g).symm
  have hyf : y ∈ Y.S.basicOpen f := by rw [hf]; exact hy'
  have hf' : f ≠ 0 := by
    intro h0
    rw [h0,Scheme.basicOpen_zero] at hyf
    exact hyf.elim
  have h0 := (map_ne_zero_iff _ a.pull.injective).mpr hs0
  have heq (P : Prime Y) (hp : P.val ∈ Y.S.basicOpen f) :
      (ord P (a.pull s) : ℝ) + (1 : ℕ) * (d • D) P = (d • R) P := by
    have hp' : a.f P.val ∈ X.S.basicOpen g := by rwa [hf] at hp
    have ht := (pullsScale a h d P).unique
      (EquationOn.pullCoeff ⟨hs0,he⟩ a P (hg hp')) hx
    rw [← ht,hD,smul_sub,Finsupp.sub_apply,Nat.cast_one,one_mul]
    abel
  have : Nonempty (a.f ⁻¹ᵁ V.1) := ⟨⟨y,hv⟩⟩
  obtain ⟨t,ht,ht'⟩ := Resolution.extend_basic hy (d • D) (d • D) _ f hf'
    1 (a.pull s) (a.pull s) h0 h0
    ((Resolution.section_iff _ _ _ _ h0).mpr fun P hp => by
      rw [heq P hp]; exact (show 0 ≤ d • R from smul_nonneg (Nat.zero_le _) hr) P)
    (fun _ _ => rfl)
  let B : Y.S.Opens := ⟨(support R)ᶜ,(Graphs.support_closed _).isOpen_compl⟩
  refine ⟨t,ht,(ht' y hv).mpr ⟨hyf,h0,Y.S.basicOpen f ⊓ B,⟨hyf,hs⟩,fun P hp => ?_⟩⟩
  have hz : R P = 0 := Classical.byContradiction fun h => hp.2 (Graphs.support_of_coeff h)
  rw [heq P hp.1,Finsupp.nsmul_apply,hz,smul_zero]

theorem generated (hE : separated E) (a : Modification Y X)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hY : QFactorial Y)
    (S A : Prime X) (hS : QCartier S.divisor) (hA : QCartier A.divisor)
    (hs : PullsTo a S.divisor (first F E))
    (ha : PullsTo a A.divisor (second F E)) (i : Fin (m+1)) :
    SemiampleQ a.f (part F E i) := by
  obtain ⟨d,hd,hd'⟩ := hY _ (integral F E i)
  obtain ⟨e,he,he'⟩ := hS
  obtain ⟨r,hr,hr'⟩ := hA
  let n := d*e*r
  refine ⟨n,Nat.mul_pos (Nat.mul_pos hd he) hr,?_,fun V y hv => ?_⟩
  · rw [show n = (e*r)*d by unfold n; ring,mul_smul]
    exact cartierNat hd' _
  by_cases h : y ∈ support (left F E i)
  · have hc : Cartier (n • ((F.v i).1 • A.divisor)) := by
      rw [smul_comm,mul_smul]
      exact cartierNat (cartierNat hr' _) _
    exact generator a hx hy (pullsScale a ha _) hc rfl (right_eff F E i)
      V y hv (Set.disjoint_left.mp (apart F E hE i) h)
  · have hc : Cartier (n • ((F.v i).2 • S.divisor)) := by
      rw [smul_comm,show n = (d*r)*e by unfold n; ring,mul_smul]
      exact cartierNat (cartierNat he' _) _
    exact generator a hx hy (pullsScale a hs _) hc (part_left F E i)
      (left_eff F E i) V y hv h

end BCHM.Comparison.FanBase
end
end
