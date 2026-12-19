module

public import BCHM.Session5.MatrixDivisor
public import BCHM.Session5.MovRows
public import BCHM.Session5.MovField
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Open charts for a matrix of sections with varying coefficients. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open NV
variable {k : Type u} [Field k] {X W B : Variety k} {n d : ℕ}
attribute [local instance] Variety.scalars

structure Chart (v : Fin d → X.F) where
  U : X.S.Opens
  ne : Nonempty U
  t : X.F
  ht : t ≠ 0
  q : Fin d → Γ(X.S,U)
  val : ∀ i, X.S.germToFunctionField U (h := ne) (q i) = t * v i

variable {v : Fin d → X.F}
def Chart.row (H : Chart v) : Row X := ⟨H.U,d,H.q⟩

private theorem topGerm {S : Scheme.{u}} (f : W.S ⟶ S) {U : W.S.Opens} [Nonempty U]
    (z : Γ(S,⊤)) : W.S.germToFunctionField U (f.appLE ⊤ U (by simp) z) =
      W.S.germToFunctionField ⊤ (f.appTop z) :=
  TopCat.Presheaf.germ_res_apply _ (homOfLE (show U ≤ f ⁻¹ᵁ ⊤ by simp)) _ _ _

theorem chartAt (hn : IsNormal X.S) {D : Divisor X} (hv : ∀ l, IsSection D ⊤ 1 (v l))
    (x : X.S) (c : Fin d → k) {s : X.F} (he : ∑ l, c l • v l = s)
    (hs : GeneratesAt D 1 s x) :
    ∃ H : Chart v, x ∈ X.S.basicOpen (H.row.sectionOf c) := by
  obtain ⟨hs,U,hx,hU⟩ := hs
  have hne : Nonempty U := ⟨⟨_,hx⟩⟩
  have reg (l) : ∃ q : Γ(X.S,U), X.S.germToFunctionField U q = s⁻¹ * v l := by
    by_cases hz : v l = 0
    · exact ⟨0,by simp [hz]⟩
    apply ExistsUnique.exists
    apply regularInCodimensionOne hn
    intro P hp
    have h := (unroundedSectionTest D ⊤ 1 _ hz).mp (hv l) P trivial
    have e := hU P hp
    simp only [Nat.cast_one,one_mul,ord] at h e
    rw [ord,Scheme.ord_mul (inv_ne_zero hs) hz,Scheme.ord_inv]
    exact_mod_cast (show (0 : ℝ) ≤ -(Scheme.ord s P.val : ℝ) + Scheme.ord (v l) P.val by linarith)
  choose q hq using reg
  let H : Chart v := ⟨U,hne,s⁻¹,inv_ne_zero hs,q,hq⟩
  have one : H.row.sectionOf c = (1 : Γ(X.S,U)) := by
    apply X.S.germToFunctionField_injective U
    change X.S.germToFunctionField U (∑ i, Row.scalar X U (c i) * q i) = _
    rw [map_sum,map_one]
    calc
      _ = s⁻¹ * ∑ i, c i • v i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hh : X.S.germToFunctionField U (Row.scalar X U (c l)) = algebraMap k X.F (c l) :=
          topGerm X.toSpec ((Scheme.ΓSpecIso (.of k)).inv (c l))
        rw [map_mul,hh,hq,Algebra.smul_def]
        ring
      _ = 1 := by rw [he,inv_mul_cancel₀ hs]
  refine ⟨H,?_⟩
  rw [one]
  change x ∈ X.S.basicOpen (1 : Γ(X.S,U))
  rw [X.S.basicOpen_one]
  exact hx

def value (g : W.S ⟶ B.S) (σ : X.F →ₐ[k] W.F) (v : Fin d → X.F)
    (c : Fin d → Γ(B.S,⊤)) : W.F :=
  ∑ l, W.S.germToFunctionField ⊤ (g.appTop (c l)) * σ (v l)

theorem Chart.formula (H : Chart v) (f : W.S ⟶ X.S) (g : W.S ⟶ B.S)
    {σ : X.F →ₐ[k] W.F} (hf : FieldMap f σ) [Nonempty (f ⁻¹ᵁ H.U)] (c : Fin d → Γ(B.S,⊤)) :
    W.S.germToFunctionField (f ⁻¹ᵁ H.U) (H.row.family f g c) = σ H.t * value g σ v c := by
  have := H.ne
  unfold value
  change W.S.germToFunctionField _ (∑ i, g.appLE ⊤ (f ⁻¹ᵁ H.U) (by simp) (c i) *
    f.app H.U (H.q i)) = _
  rw [map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul,topGerm,← fieldRestriction hf,H.val,map_mul]
  rw [mul_left_comm]
  rfl

theorem pivot_of_chart (H : Chart v) (f : W.S ⟶ X.S) (g : W.S ⟶ B.S)
    {σ : X.F →ₐ[k] W.F} (hf : FieldMap f σ) (c : Fin n → Fin n → Fin d → Γ(B.S,⊤))
    (w : W.S) (i j) (hw : w ∈ W.S.basicOpen (H.row.family f g (c i j))) :
    Pivot (fun a b => value g σ v (c a b)) w i j := by
  let V := f ⁻¹ᵁ H.U
  let q (a b) : Γ(W.S,V) := H.row.family f g (c a b)
  have hV : w ∈ V := W.S.basicOpen_le (q i j) hw
  have : Nonempty V := ⟨⟨_,hV⟩⟩
  have ht : σ H.t ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr H.ht
  have e (x : W.S) (hx : x ∈ V) (a b) :
      algebraMap (W.S.presheaf.stalk x) W.S.functionField
        (W.S.presheaf.germ _ _ hx (q a b)) = σ H.t * value g σ v (c a b) :=
    (W.S.algebraMap_germ_eq_germToFunctionField hx _).trans (H.formula f g hf _)
  have hi : value g σ v (c i j) ≠ 0 := by
    have h := ((W.S.mem_basicOpen (q i j) w hV).mp hw).map
      (algebraMap (W.S.presheaf.stalk w) W.S.functionField)
    rw [e] at h
    exact right_ne_zero_of_mul h.ne_zero
  refine ⟨hi,W.S.basicOpen (q i j),hw,fun P hp a b hab => ?_⟩
  have hP : P.val ∈ V := W.S.basicOpen_le (q i j) hp
  have h₁ := Scheme.ord_algebraMap_eq_zero_of_isUnit
    ((W.S.mem_basicOpen (q i j) _ hP).mp hp)
  have h₂ := Scheme.ord_algebraMap_nonneg
    (show W.S.presheaf.germ V _ hP (q a b) ≠ 0 from fun hz =>
      mul_ne_zero ht hab (by rw [← e _ hP,hz,map_zero]))
  rw [e,Scheme.ord_mul ht hi] at h₁
  rw [e,Scheme.ord_mul ht hab] at h₂
  exact (add_le_add_iff_left _).mp (h₁.le.trans h₂)

end BCHM.NR.Matrices
end
