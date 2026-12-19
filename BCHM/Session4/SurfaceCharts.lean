module

public import BCHM.Session1.BBAffine
public import BCHM.Session1.BoundedPairing
public import BCHM.Session1.BoundedLoss
public import BCHM.Session1.ChartClearing
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1 BB
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X} {s : X.F} {U : X.S.Opens}

theorem chartEquation (hs : Chart H s U) {x : X.S} (hx : x ∈ U) :
    LocalEquation H x s⁻¹ := by
  refine ⟨U,hx,inv_ne_zero hs.1,fun P hp => ?_⟩
  obtain ⟨_,V,hv,h⟩ := (hs.2.2.2 P.val).mp hp
  have he := h P hv
  rw [Nat.cast_one,one_mul] at he
  rw [ord,Scheme.ord_inv,Int.cast_neg]
  exact eq_neg_of_add_eq_zero_right he

/-- Clearing the complement of an affine chart, with one extra copy
of its defining section, realizes every nonempty basic open as a chart. -/
theorem refineChart (hx : IsNormal X.S) (hs : Chart H s U)
    [Nonempty U] (a : Γ(X.S,U)) (hz : (X.S.basicOpen a : Set X.S).Nonempty) :
    ∃ n : ℕ, 0 < n ∧ Chart (n • H) (X.S.germToFunctionField U a * s^n)
        (X.S.basicOpen a) := by
  let f := X.S.germToFunctionField U a
  obtain ⟨z,hz⟩ := hz
  have hf : f ≠ 0 := by
    have hu := X.S.basicOpen_le a hz
    unfold f
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hu]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen a z hu).mp hz).ne_zero
  have ha : a ≠ 0 := fun h => hf (by simp [f,h])
  have h₀ (P : Prime X) (hP : P.val ∈ U) : (ord P s : ℝ) + H P = 0 := by
    obtain ⟨_,V,hv,h⟩ := (hs.2.2.2 P.val).mp hP
    simpa using h P hv
  have h₁ (P : Prime X) (hP : P.val ∉ U) : 0 < (ord P s : ℝ) + H P := by
    simpa using generator_boundary hs.1 hs.2.1 P trivial (fun h => hP ((hs.2.2.2 _).mpr h))
  obtain ⟨m,hm⟩ := clear_poles (V := U) (W := ⊤) 0 H f s hf hs.1
    (fun P hP => by
      rw [Finsupp.zero_apply,add_zero]
      exact_mod_cast (Scheme.ord_algebraMap_section_nonneg (⟨P.val,hP⟩ : U) ha))
    h₀ (fun P _ => h₁ P)
  let b := f * s^(m+1)
  have hb := mul_ne_zero hf (pow_ne_zero (m+1) hs.1)
  have eq (P : Prime X) :
      (ord P b : ℝ) + ((m+1) • H) P =
      ((ord P (f*s^m) : ℝ) + (0+m • H) P) + ((ord P s : ℝ) + H P) := by
    rw [show b = f*s^m*s by simp only [b,pow_succ,mul_assoc],
      ord,Scheme.ord_mul (mul_ne_zero hf (pow_ne_zero m hs.1)) hs.1,Int.cast_add,
      add_smul,one_smul,zero_add,Finsupp.add_apply]
    unfold ord; ring
  refine ⟨m+1,Nat.succ_pos _,hb,(unroundedSectionTest _ _ _ _ hb).mpr ?_,
    hs.2.2.1.basicOpen a,fun x => ?_⟩
  · intro P _
    rw [Nat.cast_one,one_mul,eq]
    exact add_nonneg (hm P trivial) (by simpa using
      (unroundedSectionTest _ _ _ _ hs.1).mp hs.2.1 P trivial)
  have hval (h : x ∈ U) : algebraMap _ X.S.functionField (X.S.presheaf.germ U x h a) =
      (s^(m+1))⁻¹ * b := by
    rw [X.S.algebraMap_germ_eq_germToFunctionField]
    unfold b
    rw [mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ hs.1),mul_one]
  constructor
  · intro h
    have hU := X.S.basicOpen_le a h
    exact Bounded.Pairing.unit_generates (chartEquation (hs.power (Nat.succ_pos m)) hU)
      _ ((X.S.mem_basicOpen _ _ hU).mp h) (hval hU)
  intro hg
  have hU : x ∈ U := by
    obtain ⟨_,V,hv,h⟩ := id hg
    apply (hs.2.2.2 x).mpr
    refine ⟨hs.1,V,hv,fun P hP => ?_⟩
    rw [Nat.cast_one,one_mul]
    apply h₀
    by_contra hn
    have he := h P hP
    rw [Nat.cast_one,one_mul,eq] at he
    exact (add_pos_of_nonneg_of_pos (hm P trivial) (h₁ P hn)).ne' he
  obtain ⟨u,hu,hu'⟩ := Bounded.Loss.gen_unit hx
    (chartEquation (hs.power (Nat.succ_pos m)) hU) hg
  have hu'' := IsFractionRing.injective _ X.S.functionField ((hval hU).trans hu'.symm)
  exact (X.S.mem_basicOpen a x hU).mpr (hu''.symm ▸ hu)

theorem chartBasis (hx : IsNormal X.S) (ha : AffineSystem H) (O : X.S.Opens)
    (x : X.S) (ho : x ∈ O) :
    ∃ (m : ℕ) (t : X.F) (V : X.S.Opens), 0 < m ∧ x ∈ V ∧ V ≤ O ∧ Chart (m • H) t V := by
  obtain ⟨s,U,hxU,hs⟩ := ha.2 x
  have : Nonempty U := ⟨⟨x,hxU⟩⟩
  obtain ⟨a,ha',hx'⟩ := hs.2.2.1.exists_basicOpen_le ⟨x,ho⟩ hxU
  obtain ⟨m,hm,h⟩ := refineChart hx hs a ⟨x,hx'⟩
  exact ⟨m,_,_,hm,hx',ha',h⟩

end BCHM.Session4
end
end
