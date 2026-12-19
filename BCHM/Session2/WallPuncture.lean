module

public import BCHM.Session2.WallRelated
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! In slope zero the other prime descends to the vanishing locus of
a single base function. Record the open and the vanishing order. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W}

structure Puncture (D : TwoFloors X W) where
  O : W.S.Opens
  affine : IsAffineOpen O
  a : X.F
  h : ℕ
  pos : 0 < h
  equation : Principal (h • D.A.divisor) a
  off : (O : Set W.S) ⊆ (D.f.f '' D.A.locus)ᶜ
  contains : ∀ P : Prime X, P ≠ D.A → D.f.f P.val ∈ O

theorem puncture (h : D.ρ = 0) : Nonempty (Puncture D) := by
  have := D.affine
  have hx := D.dlt.1.2.1.1
  have hw := D.contr.2.1
  obtain ⟨d,a,hd,ha⟩ := D.relation
  rw [h,Rat.cast_zero,zero_smul,add_zero] at ha
  let t := D.f.pull.symm a
  have ht (P : Prime X) (Q : Prime W) (he : D.f.f P.val = Q.val) :
      (ord Q t : ℝ) = d * D.A.divisor P := by
    rw [← D.f.ord_pull hw hx P Q he]
    dsimp [t]
    rw [RingEquiv.apply_symm_apply,← ha.2,Finsupp.smul_apply,nsmul_eq_mul]
  have hr (w : W.S) : Reg w t := by
    apply regOfLocal hw
    refine .inr fun Q _ => ?_
    obtain ⟨P,hP⟩ := (D.f.primeOver hw Q).exists
    rw [Finsupp.zero_apply,add_zero,ht P Q hP]
    exact mul_nonneg (Nat.cast_nonneg _) (primeEffective D.A P)
  obtain ⟨b,hb⟩ := exists_germToFunctionField_eq_of_forall_mem_range W.S ⊤ t (fun w => hr w.val)
  have hb' (Q : Prime W) : Q.val ∈ W.S.basicOpen b ↔ ord Q t = 0 := by
    have := primeDVR hw Q
    have h' := hb
    rw [← W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top Q.val)] at h'
    have ht' : t ≠ 0 := (map_ne_zero _).mpr ha.1
    have hn : W.S.presheaf.germ ⊤ Q.val trivial b ≠ 0 := by
      intro hz
      apply ht'
      rw [← h',hz,map_zero]
    rw [W.S.mem_basicOpen b Q.val trivial]
    constructor
    · intro hu
      rw [← h']
      exact Scheme.ord_algebraMap_eq_zero_of_isUnit hu
    intro he
    by_contra hu
    have hm := (Scheme.mem_maximalIdeal_iff_one_le_ord hn).mp hu
    unfold ord at he
    rw [h',he] at hm
    omega
  have hp (P : Prime X) : D.f.f P.val ∈ W.S.basicOpen b ↔ P ≠ D.A := by
    let Q : Prime W := ⟨_,D.small P⟩
    change Q.val ∈ W.S.basicOpen b ↔ _
    rw [hb',← Int.cast_eq_zero (α := ℝ),ht P Q rfl]
    by_cases he : P = D.A
    · subst P
      simp [Prime.divisor,hd.ne']
    simp [Prime.divisor,he,Ne.symm he]
  refine ⟨⟨W.S.basicOpen b,(isAffineOpen_top _).basicOpen b,a,d,hd,ha,?_,
    fun P hP => (hp P).mpr hP⟩⟩
  rintro _ hw ⟨x,hx,rfl⟩
  have hs := (specializes_iff_mem_closure.mpr hx).map D.f.f.continuous
  exact (hp D.A).mp (hs.mem_open (W.S.basicOpen b).isOpen hw) rfl

end BCHM.Comparison.WallChart
end
