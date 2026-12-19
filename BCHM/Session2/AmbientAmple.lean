module

public import BCHM.Session2.AmbientGeometry
import BCHM.Session2.ResolutionComposite
import BCHM.Session2.Coefficients
import BCHM.Session1.SystemsTwists
import BCHM.Session3.AmpleModels
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The exceptional coefficient is chosen last. The lower bound on
the tensor power may include an arbitrary additional finite cost on
the strict transform. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Ambient
open Resolution Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {n : ℕ} {A : Setup k n}
  {V : Input A X} {l : ℕ}

theorem scaleAmple {π : X.S ⟶ W.S} {D : Divisor X} (hd : Ample π D)
    {r : ℝ} (hr : 0 < r) : Ample π (r • D) := by
  obtain ⟨s,c,H,h,rfl⟩ := hd
  exact ⟨s,fun i => r*c i,H,fun i => ⟨mul_pos hr (h i).1,(h i).2⟩,
    by simp only [Finset.smul_sum,smul_smul]⟩

theorem addIndex {D G : Divisor X} (hd : QCartier D) (hg : QCartier G) : QCartier (D+G) := by
  obtain ⟨m,hm,hD⟩ := hd
  obtain ⟨n,hn,hG⟩ := hg
  refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
  rw [smul_add,mul_smul,mul_smul,smul_comm m n D]
  exact cartierAdd (cartierNat hD n) (cartierNat hG m)

theorem scaleIndex {D : Divisor X} (hd : QCartier D) (c : ℚ) : QCartier ((c:ℝ) • D) := by
  obtain ⟨m,hm,h⟩ := hd
  refine ⟨c.den*m,Nat.mul_pos c.den_pos hm,?_⟩
  rw [mul_smul,smul_comm m (c:ℝ),← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast c.den_ne_zero : (c.den:ℝ) ≠ 0),
    Int.cast_smul_eq_zsmul]
  exact cartierInt h _

theorem pullMultiple (g : Modification Y X) (hx : IsNormal X.S)
    {D : Divisor X} {G : Divisor Y} (h : PullsTo g D G) {m : ℕ} (hc : Cartier (m • D)) :
    Cartier (m • G) ∧ PullsTo g (m • D) (m • G) := by
  have hm : PullsTo g (m • D) (m • G) := by
    intro P
    simpa only [Nat.cast_smul_eq_nsmul,Finsupp.smul_apply,nsmul_eq_mul] using
      coeffSmul (h P) (m:ℝ)
  obtain ⟨B,hB,hc'⟩ := hc.pull hx g
  have he : m • G = B := Finsupp.ext fun P => (hm P).unique (hB P) hx
  exact ⟨he.symm ▸ hc',hm⟩

theorem Model.tail (U : Model V l) {D : Divisor A.X} {G : Divisor U.Y}
    (h : PullsTo U.g D G) (hd : Ample A.smallMap.f D) (hq : QCartier D) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : ℕ, ∀ n ≥ b,
      AmpleCartier (U.g.f ≫ A.smallMap.f) (-U.E + n • m • G) := by
  have := isProper_of_isProjectiveMorphism _ U.g.projective.1
  have := isProper_of_isProjectiveMorphism _ A.smallMap.projective.1
  obtain ⟨m,hm,ha⟩ := Session3.Models.ampleMultiple (Bounded.rationalOfQCartier hq) hd
  obtain ⟨hc,hp⟩ := pullMultiple U.g A.normalX h ha.1
  have he : AmpleCartier U.g.f (-U.E) :=
    ample_cartier _ (by simpa using cartierInt U.exceptional.1 (-1)) U.exceptional.2.2.1
  refine ⟨m,hm,ample_composite_tail A.smallMap U.g (compose A.smallMap U.g) rfl
    A.normalX U.normal _ _ _ ha hc he ?_⟩
  intro x
  obtain ⟨W,t,hw,ht,ht'⟩ := ha.1 x
  refine ⟨W,t,hw,ht,ht',fun P hP => ?_⟩
  exact (hp P).unique ((show EquationOn (m • D) W t from ⟨ht,ht'⟩).pullCoeff U.g P hP) A.normalX

theorem Model.perturb (U : Model V l) {D : Divisor A.X} {G : Divisor U.Y}
    (h : PullsTo U.g D G) (hd : Ample A.smallMap.f D) (hq : QCartier D)
    (r : ℚ) (hr : 0 < r) (c : ℝ) (hc : 0 < c) :
    ∃ δ : ℚ, 0 < δ ∧ (δ:ℝ) • U.T ≤ c • U.B ∧
      Ample (U.g.f ≫ A.smallMap.f) ((r:ℝ) • U.H + G - (δ:ℝ) • U.E) ∧
      QCartier ((r:ℝ) • U.H + G - (δ:ℝ) • U.E) := by
  obtain ⟨m,hm,b,hb⟩ := U.tail h hd hq
  have hcost (P : Prime U.Z) (hp : P ∈ U.B.support) :
      ∃ a : ℕ, U.T P ≤ a * (c * U.B P) := by
    have hp' := lt_of_le_of_ne (U.bad.2.2 P) (Finsupp.mem_support_iff.mp hp).symm
    obtain ⟨a,ha⟩ := exists_nat_gt (U.T P / (c * U.B P))
    exact ⟨a,(div_le_iff₀ (mul_pos hc hp')).mp ha.le⟩
  choose! a ha using hcost
  let j := b + U.B.support.sup a + 1
  have hj : 0 < j := Nat.succ_pos _
  let δ := ((j:ℚ)*m)⁻¹
  have hd' : 0 < δ := inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hj) (Nat.cast_pos.mpr hm))
  have he : (δ:ℝ) = ((j:ℝ)*m)⁻¹ := by simp [δ]
  refine ⟨δ,hd',?_,?_,?_⟩
  · intro P
    change ((δ:ℝ) • U.T) P ≤ (c • U.B) P
    rw [Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,he,
      inv_mul_le_iff₀ (mul_pos (Nat.cast_pos.mpr hj) (Nat.cast_pos.mpr hm))]
    by_cases hp : P ∈ U.B.support
    · apply (ha P hp).trans
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hc.le (U.bad.2.2 P))
      have hle : a P ≤ j := (Finset.le_sup hp).trans (by unfold j; omega)
      exact_mod_cast hle.trans (Nat.le_mul_of_pos_right j hm)
    · have hz := Finsupp.notMem_support_iff.mp hp
      rw [U.offE P hz,hz,mul_zero,mul_zero]
  · have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
    have hδ : 0 < (δ:ℝ) := by exact_mod_cast hd'
    have hA := ampleOfCartier (hb j (by unfold j;omega))
    have ht := scaleAmple (U.moving.2.1.2 _ hA ((δ:ℝ)/r) (div_pos hδ hr')) hr'
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hr'.ne',smul_add,smul_neg,
      ← Nat.cast_smul_eq_nsmul ℝ j,← Nat.cast_smul_eq_nsmul ℝ m,smul_smul,smul_smul,
      he,mul_assoc,inv_mul_cancel₀ (show (j:ℝ)*m ≠ 0 from
        (mul_pos (Nat.cast_pos.mpr hj) (Nat.cast_pos.mpr hm)).ne'),one_smul] at ht
    rwa [he,sub_eq_add_neg,add_assoc,add_comm G]
  · obtain ⟨d,hd,hc⟩ := hq
    have hG : QCartier G := ⟨d,hd,(pullMultiple U.g A.normalX h hc).1⟩
    rw [sub_eq_add_neg,← neg_smul,← Rat.cast_neg]
    exact addIndex (addIndex (scaleIndex ⟨1,one_pos,by simpa using U.moving.1⟩ r) hG)
      (scaleIndex ⟨1,one_pos,by simpa using U.exceptional.1⟩ _)

end BCHM.Comparison.Ambient
end
