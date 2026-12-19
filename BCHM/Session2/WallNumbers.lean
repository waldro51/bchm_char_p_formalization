module

public import BCHM.Session2.ResolutionFanBase
public import BCHM.Numerical
import BCHM.Session5.Principal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The null face of a fan wall. Evaluate the nef summands separately
and use the unit triangular coefficients to eliminate every nonadjacent
degree. This argument works for all limits of effective curve classes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
open Session1
variable {k : Type u} [Field k] {X W : Variety k} {m : ℕ} {F : Fan m} {i : Fin m}

namespace WallNumbers
def term (F : Fan m) (E : Fin (m+1) → Prime X) (i : Fin m) (j : Fin (m+1)) : Divisor X :=
  if j = 0 ∨ j = Fin.last m then 0 else if j ≤ i.castSucc then left F E j else right F E j

theorem adjacent (v w : Ray) (h : det v w = 1) (ρ l x y : ℝ)
    (hs : v.1 * x + w.1 * y = -l) (ha : v.2 * x + w.2 * y = ρ*l) :
    x = -(w.2 + ρ * w.1)*l ∧ y = (v.2 + ρ * v.1)*l := by
  unfold det at h
  have hd : (v.1 : ℝ) * w.2 - v.2 * w.1 = 1 := by exact_mod_cast h
  constructor
  · linear_combination (w.2 : ℝ) * hs - (w.1 : ℝ) * ha - x * hd
  · linear_combination (v.1 : ℝ) * ha - (v.2 : ℝ) * hs - y * hd

theorem leftZero (E : Fin (m+1) → Prime X) (φ : Divisor X →ₗ[ℝ] ℝ)
    (h : ∀ j, φ (term F E i j) = 0) (j : Fin (m+1)) (hj : j < i.castSucc) :
    φ (E j).divisor = 0 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hcs : i.castSucc.val = i.val := rfl
    let l : Fin m := ⟨j.val,by omega⟩
    have hls : l.succ.val = j.val + 1 := rfl
    have hlast : (Fin.last m).val = m := rfl
    have he : l.castSucc = j := rfl
    have hj' : l.succ ≤ i.castSucc := by omega
    have hfin0 : (0 : Fin (m+1)).val = 0 := rfl
    have hn : l.succ ≠ 0 ∧ l.succ ≠ Fin.last m := by omega
    have ht := h l.succ
    rw [term,if_neg (not_or.mpr hn),if_pos hj',left,map_sum,Finset.sum_eq_single j] at ht
    · have hc : det (F.v j) (F.v l.succ) = 1 := F.regular l
      rwa [if_pos (show j < l.succ by omega),hc,one_smul] at ht
    · intro b _ hb
      split
      next hlt =>
        have hbj : b < j := by omega
        rw [map_zsmul,ih b hbj (hbj.trans hj),smul_zero]
      exact map_zero φ
    · simp

theorem rightZero (E : Fin (m+1) → Prime X) (φ : Divisor X →ₗ[ℝ] ℝ)
    (h : ∀ j, φ (term F E i j) = 0) (j : Fin (m+1)) (hj : i.succ < j) :
    φ (E j).divisor = 0 := by
  induction j using WellFoundedGT.induction with
  | ind j ih =>
    have hcs : i.castSucc.val = i.val := rfl
    have hsu : i.succ.val = i.val + 1 := rfl
    let l : Fin m := ⟨j.val-1,by omega⟩
    have hls : l.castSucc.val = j.val-1 := rfl
    have hlast : (Fin.last m).val = m := rfl
    have he : l.succ = j := by ext; simp [l]; omega
    have hj' : ¬ l.castSucc ≤ i.castSucc := by omega
    have hfin0 : (0 : Fin (m+1)).val = 0 := rfl
    have hn : l.castSucc ≠ 0 ∧ l.castSucc ≠ Fin.last m := by omega
    have ht := h l.castSucc
    rw [term,if_neg (not_or.mpr hn),if_neg hj',right,map_sum,Finset.sum_eq_single j] at ht
    · have hc : det (F.v l.castSucc) (F.v j) = 1 := by rw [← he,F.regular]
      rwa [if_pos (show l.castSucc < j by omega),hc,one_smul] at ht
    · intro b _ hb
      split
      next hlt =>
        have hbj : j < b := by omega
        rw [map_zsmul,ih b hbj (hj.trans hbj),smul_zero]
      exact map_zero φ
    · simp

theorem pairSum (E : Fin (m+1) → Prime X) (φ : Divisor X →ₗ[ℝ] ℝ)
    (h : ∀ j, φ (term F E i j) = 0) (c : Fin (m+1) → ℝ) :
    φ (∑ j, c j • (E j).divisor) = c i.castSucc * φ (E i.castSucc).divisor +
      c i.succ * φ (E i.succ).divisor := by
  have hcs : i.castSucc.val = i.val := rfl
  have hsu : i.succ.val = i.val + 1 := rfl
  rw [map_sum,← Finset.sum_subset (s₁ := {i.castSucc,i.succ}) (Finset.subset_univ _)]
  · rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using (show i.castSucc ≠ i.succ by omega)),Finset.sum_singleton,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  · intro j _ hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    rw [map_smul]
    rcases (show j < i.castSucc ∨ i.succ < j by omega) with hlt|hlt
    · rw [leftZero E φ h j hlt,smul_zero]
    · rw [rightZero E φ h j hlt,smul_zero]

theorem slopePos (F : Fan m) (ρ : ℚ) (hp : 0 ≤ ρ) (j : Fin (m+1)) (hj : 0 < j) :
    0 < ((F.v j).2 : ℝ) + ρ * (F.v j).1 := by
  have hr : 0 < (F.v j).2 := by simpa [F.first,det] using FanBase.positive F 0 j hj
  positivity

structure Test (F : Fan m) (i : Fin m) (X W : Variety k) where
  π : Modification X W
  affine : IsAffine W.S
  normal : IsNormal W.S
  factorial : QFactorial X
  E : Fin (m+1) → Prime X
  distinct : Function.Injective E
  disjoint : separated E
  K : Divisor X
  B : Divisor X
  rational : RationalDiv B
  dlt : Dlt K ((∑ j, (E j).divisor) + B)
  smallB : 0 ≤ B ∧ (∀ j, B (E j) = 0) ∧ ∀ P, B P < 1
  ρ : ℚ
  κ : ℚ
  positive : 0 < κ
  L : Divisor X
  first : L = -∑ j, (F.v j).1 • (E j).divisor
  second : QPrincipal ((∑ j, (F.v j).2 • (E j).divisor) - (ρ : ℝ) • L)
  adjoint : QPrincipal (K + (∑ j, (E j).divisor) + B + (κ : ℝ) • L)
  span : ∀ D : Divisor X, RCartier D → ∃ (a : ℝ) (b : Fin (m+1) → ℝ),
    NumEq π.f D (a • L + ∑ j, b j • (E j).divisor)
  generic : ∃ U : W.S.Opens, π.f (E i.castSucc).val ∈ U ∧
    ∀ C : Curve X, C.Vertical π.f → (∃ x, π.f (C.f x) ∈ U) → degree C L = 0
  part : Fin (m+1) → Divisor X
  nef : ∀ j, part j = 0 ∨ Nef π.f (part j)
  eliminate : ∀ φ : Divisor X →ₗ[ℝ] ℝ, (∀ j, φ (part j) = 0) → ∀ j, φ (term F E i j) = 0
  guard : Nef π.f L ∨ (Nef π.f (right F E i.castSucc) ∧
    0 < ((F.v i.castSucc).2 : ℝ) + ρ * (F.v i.castSucc).1)
  after : 0 < ((F.v i.succ).2 : ℝ) + ρ * (F.v i.succ).1

def Test.H (A : Test F i X W) : Divisor X := ∑ j, A.part j

def standard (A : Stage F i X W) : Test F i X W where
  π := A.π
  affine := A.affine
  normal := A.normal
  factorial := A.factorial
  E := A.E
  distinct := A.distinct
  disjoint := A.disjoint
  K := A.K
  B := A.B
  rational := A.rational
  dlt := A.dlt
  smallB := A.smallB
  ρ := A.ρ
  κ := A.κ
  positive := A.positive
  L := A.L
  first := A.first
  second := A.second
  adjoint := A.adjoint
  span := A.span
  generic := A.generic
  part := term F A.E i
  nef := by
    intro j
    unfold term
    split
    · exact .inl rfl
    next hn =>
      right
      split
      next hj => exact A.leftNef j (not_or.mp hn).1 hj
      next hj => exact A.rightNef j (not_or.mp hn).1 (le_of_not_ge hj)
  eliminate := fun _ h => h
  guard := by
    by_cases hi : i.val = 0
    · exact .inl (A.initial hi)
    have hj : 0 < i.castSucc := Nat.pos_of_ne_zero hi
    exact .inr ⟨A.rightNef i.castSucc hj.ne' le_rfl,slopePos F A.ρ A.pos _ hj⟩
  after := slopePos F A.ρ A.pos _ (by simp)

variable [IsAlgClosed k] (A : Test F i X W) {α : CurveClass X}

def functional (h : α ∈ Cone A.π.f) : Divisor X →ₗ[ℝ] ℝ where
  toFun := α
  map_add' D E := by
    simpa using cone_linear A.dlt.1.2.1.1 (realCartierOfFactorial A.factorial D)
      (realCartierOfFactorial A.factorial E) 1 h
  map_smul' t D := by
    have h0 : α 0 = 0 := by
      simpa using (cone_linear A.dlt.1.2.1.1 realZero realZero 1 h).symm
    simpa [h0] using cone_linear A.dlt.1.2.1.1 realZero
      (realCartierOfFactorial A.factorial D) t h

theorem num (h : α ∈ Cone A.π.f) {D G : Divisor X} (he : NumEq A.π.f D G) :
    functional A h D = functional A h G := by
  have hr := realCartierOfFactorial A.factorial
  exact cone_eq (hr D) (hr G) (fun _ hv => degree_eq A.dlt.1.2.1.1 (hr D) (hr G) he hv) h

theorem principal (h : α ∈ Cone A.π.f) {D : Divisor X} (hd : QPrincipal D) :
    functional A h D = 0 := by
  obtain ⟨n,s,hn,hs⟩ := hd
  have he : RelLinEq A.π.f D 0 := by
    refine ⟨1,fun _ => (n:ℝ)⁻¹,fun _ => n • D,fun _ => Session5.principalTwist hs _,?_⟩
    rw [sub_zero,Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_pos.mpr hn).ne']
  exact (num A h (numericalOfLinear _ A.π.projective A.dlt.1.2.1.1 D 0 he)).trans (map_zero _)

theorem nonneg (h : α ∈ Cone A.π.f) {D : Divisor X} (hd : Nef A.π.f D) :
    0 ≤ functional A h D :=
  cone_nonneg hd.1 ((nefCurveCriterion _ A.π.projective A.dlt.1.2.1.1 _ hd.1).mp hd) h

theorem termNonneg (h : α ∈ Cone A.π.f) (j : Fin (m+1)) :
    0 ≤ functional A h (A.part j) := by
  rcases A.nef j with he|hn
  · rw [he,map_zero]
  exact nonneg A h hn

theorem parts (h : α ∈ Cone A.π.f) (hw : α A.H = 0) :
    ∀ j, functional A h (A.part j) = 0 := by
  change functional A h (∑ j, A.part j) = 0 at hw
  rw [map_sum] at hw
  exact fun j => (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => termNonneg A h l)).mp hw j
    (Finset.mem_univ _)

theorem zeros (h : α ∈ Cone A.π.f) (hw : α A.H = 0) :
    ∀ j, functional A h (term F A.E i j) = 0 :=
  A.eliminate _ (parts A h hw)

theorem degrees (h : α ∈ Cone A.π.f) (hw : α A.H = 0) :
    α (A.E i.castSucc).divisor = -((F.v i.succ).2 + (A.ρ:ℝ) * (F.v i.succ).1)*α A.L ∧
    α (A.E i.succ).divisor = ((F.v i.castSucc).2 + (A.ρ:ℝ) * (F.v i.castSucc).1)*α A.L := by
  let φ := functional A h
  have hh := zeros A h hw
  apply adjacent _ _ (F.regular i)
  · have he : (∑ j, (F.v j).1 • (A.E j).divisor) = -A.L := by rw [A.first,neg_neg]
    have hf := congrArg φ he
    simp only [← Nat.cast_smul_eq_nsmul ℝ,map_neg] at hf
    exact (pairSum A.E φ hh (fun j => ((F.v j).1 : ℝ))).symm.trans hf
  · have he := principal A h A.second
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
    simp only [← Nat.cast_smul_eq_nsmul ℝ] at he
    exact (pairSum A.E φ hh (fun j => ((F.v j).2 : ℝ))).symm.trans he

theorem Lnonneg (h : α ∈ Cone A.π.f) (hw : α A.H = 0) :
    0 ≤ α A.L := by
  have hcs : i.castSucc.val = i.val := rfl
  have hsu : i.succ.val = i.val + 1 := rfl
  rcases A.guard with hL|⟨hn,hp⟩
  · exact nonneg A h hL
  have he : functional A h (right F A.E i.castSucc) = α (A.E i.succ).divisor := by
    rw [right,map_sum,Finset.sum_eq_single i.succ]
    · rw [if_pos (show i.castSucc < i.succ by omega),F.regular,one_smul]
      rfl
    · intro j _ hj
      split
      next hlt =>
        rw [map_zsmul,rightZero A.E _ (zeros A h hw) j (by omega),smul_zero]
      exact map_zero _
    · simp
  have hfin0 : (0 : Fin (m+1)).val = 0 := rfl
  have ht := nonneg A h hn
  rw [he,(degrees A h hw).2] at ht
  exact nonneg_of_mul_nonneg_right ht hp

theorem proportional {β : CurveClass X} (h : α ∈ Cone A.π.f) (hh : β ∈ Cone A.π.f)
    (hw : α A.H = 0) (hw' : β A.H = 0)
    (t : ℝ) (ht : α A.L = t * β A.L) : α = t • β := by
  have he (j : Fin (m+1)) : α (A.E j).divisor = t * β (A.E j).divisor := by
    by_cases h₁ : j = i.castSucc
    · rw [h₁,(degrees A h hw).1,(degrees A hh hw').1,ht,mul_left_comm]
    by_cases h₂ : j = i.succ
    · rw [h₂,(degrees A h hw).2,(degrees A hh hw').2,ht,mul_left_comm]
    have hcs : i.castSucc.val = i.val := rfl
    have hsu : i.succ.val = i.val + 1 := rfl
    change functional A h (A.E j).divisor = t * functional A hh (A.E j).divisor
    rcases (show j < i.castSucc ∨ i.succ < j by omega) with hj|hj
    · rw [leftZero _ _ (zeros A h hw) j hj,leftZero _ _ (zeros A hh hw') j hj,mul_zero]
    · rw [rightZero _ _ (zeros A h hw) j hj,rightZero _ _ (zeros A hh hw') j hj,mul_zero]
  funext D
  obtain ⟨a,b,hab⟩ := A.span D (realCartierOfFactorial A.factorial D)
  change functional A h D = t * functional A hh D
  rw [num A h hab,num A hh hab]
  simp only [map_add,map_smul,map_sum,smul_eq_mul,mul_add,Finset.mul_sum]
  exact congrArg₂ (·+·) (by change a * α A.L = t * (a * β A.L); rw [ht,mul_left_comm])
    (Finset.sum_congr rfl fun j _ => by
      change b j * α (A.E j).divisor = t * (b j * β (A.E j).divisor)
      rw [he,mul_left_comm])

theorem nullPositive (h : α ∈ Cone A.π.f) (hw : α A.H = 0)
    (hne : α ≠ 0) : 0 < α A.L ∧ α (A.E i.castSucc).divisor < 0 := by
  have hl : 0 < α A.L := lt_of_le_of_ne (Lnonneg A h hw) (by
    intro he
    exact hne (by simpa using proportional A h h hw hw 0 (by rw [zero_mul,he])))
  rw [(degrees A h hw).1]
  have hsu : i.succ.val = i.val + 1 := rfl
  have hfin0 : (0 : Fin (m+1)).val = 0 := rfl
  exact ⟨hl,mul_neg_of_neg_of_pos (neg_lt_zero.mpr A.after) hl⟩

theorem wallNonneg (h : α ∈ Cone A.π.f) : 0 ≤ α A.H := by
  change 0 ≤ functional A h (∑ j, A.part j)
  rw [map_sum]
  exact Finset.sum_nonneg fun j _ => termNonneg A h j

theorem wallNef : Nef A.π.f A.H := by
  have hr := realCartierOfFactorial A.factorial A.H
  apply (nefCurveCriterion _ A.π.projective A.dlt.1.2.1.1 _ hr).mpr
  intro C hc
  simpa only [Curve.cls,if_pos hr] using wallNonneg A (curve_mem hc)

end WallNumbers
end BCHM.Comparison
end
