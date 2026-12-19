module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirFaceStein
public import BCHM.Session4.Lengths
import BCHM.Session1.Linear
import Mathlib.Tactic.Linarith

/-! A uniform nef correction from length bounds on the ambient model
and on lower dimensional centers separately. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 NV
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z U : Variety k}
variable {π : X.S ⟶ U.S} {K B M : Divisor X} {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem nef_gap (hp : p.Prime) (hr : InScope p X) (hπ : ProjectiveOver π)
    (h : LC K B) (hm : RCartier M)
    (hf : ∀ C : Curve X, C.Vertical π → 0 ≤ degree C M)
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : 2 * p ≤ c * δ)
    (hg : ∀ C : Curve X, C.Vertical π →
      δ ≤ degree C M ∨ 0 ≤ degree C (K+B+c • M)) :
    Nef π (K+B+c • M) := by
  obtain ⟨n,hn,_⟩ := h.2.1.2.1
  have hnp : n ≤ p := by exact_mod_cast (hn.symm.trans_lt hr.inRange.2).le
  have hx := h.2.1.1
  have hD := h.2.1.2.2
  obtain ⟨F,_,hF,_,hdecomp⟩ := coneDecomposition hp hr hπ hn K B h
  have hRm := realAdd hD (realSmul hm c)
  have hcurve (C : Curve X) (hC : C ∈ F) : 0 ≤ degree C (K+B+c • M) := by
    rcases hg C (hF C hC).1.1 with hd | hd
    · rw [linearDegree hx C _ _ _ hD hm]
      have hl : (n : ℝ) ≤ p := by exact_mod_cast hnp
      linarith [(hF C hC).2.2.2, mul_le_mul_of_nonneg_left hd hc]
    exact hd
  apply (nefCurveCriterion π hπ hx _ hRm).mpr
  intro C hC
  obtain ⟨β,hβ,hβd,l,T,t,ht,he⟩ := hdecomp C.cls (curve_mem hC)
  have hβm := cone_nonneg hm hf hβ
  have hβd' : 0 ≤ β (K+B+c • M) := by
    rw [cone_linear hx hD hm _ hβ]
    exact add_nonneg hβd (mul_nonneg hc hβm)
  have hEval := congrFun he (K+B+c • M)
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Curve.cls,ite_eq_left hRm] at hEval
  rw [hEval]
  exact add_nonneg hβd' (Finset.sum_nonneg fun i _ =>
    mul_nonneg (ht i).2 (hcurve _ (ht i).1))

omit [IsAlgClosed k] [CharP k p] in
theorem restricted_real {i : Y.S ⟶ X.S} {A : Divisor Y}
    (h : Restricts i M A) : RCartier A := by
  obtain ⟨n,c,D,E,h,_,e⟩ := h
  exact ⟨n,c,E,fun i => (h i).2.1,e⟩

theorem corrected_on_image (hp : p.Prime) (hr : InScope p Y) (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) {D : Divisor X} (hd : RCartier D) (hm : Nef π M)
    (hz : ∀ C : Curve X, C.Vertical π → degree C M = 0 → 0 ≤ degree C D)
    {i : Y.S ⟶ X.S} (hi : ProjectiveOver i) {L G : Divisor Y} (hl : LC L G)
    (hres : Restricts i D (L+G))
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : 2 * p ≤ c * δ) (hpol : Polar i π M δ)
    (C : Curve X) (hv : C.Vertical π) (hrg : Set.range C.f ⊆ Set.range i) :
    0 ≤ degree C (D + c • M) := by
  have hy := hl.2.1.1
  obtain ⟨A,hA⟩ : ∃ A, Restricts i M A := by
    obtain ⟨n,e,E,hE,h⟩ := hm.1
    choose T hT using fun j => restrictCartier_exists hx i (hE j)
    exact ⟨_,n,e,E,T,hT,h,rfl⟩
  have hA' := restricted_real hA
  have htest (E : Curve Y) (he : E.Vertical (i ≫ π)) :
      0 ≤ degree E A ∧ (degree E A = 0 → 0 ≤ degree E (L+G)) := by
    rw [deg_eq hy hx E hi hA,deg_eq hy hx E hi hres]
    by_cases hne : ∃ x y, (E.f ≫ i) x ≠ (E.f ≫ i) y
    · let T : Curve X := ⟨E.T,E.normal,E.dim,E.proper,E.f ≫ i,by
        rw [Category.assoc,hi.2,E.overK],hne⟩
      exact ⟨(nefCurveCriterion π hπ hx _ hm.1).mp hm T he,hz T he⟩
    push Not at hne
    rw [map_const hy E hne hm.1,map_const hy E hne hd]
    exact ⟨le_rfl,fun _ => le_rfl⟩
  have hn : Nef (i ≫ π) (L+G+c • A) := by
    apply nef_gap hp hr (proj_comp hi hπ) hl hA' (fun E hE => (htest E hE).1) hc hδ
    intro E hE
    by_cases hzero : degree E A = 0
    · right
      rw [linearDegree hy E _ _ _ hl.2.1.2.2 hA',hzero,mul_zero,add_zero]
      exact (htest E hE).2 hzero
    left
    rw [deg_eq hy hx E hi hA] at hzero ⊢
    exact hpol.gap hy E hE hzero
  have hmem : C.cls ∈ ConeOn π (Set.range i) := by
    apply subset_closure
    exact ⟨1,fun _ => C,fun _ => 1,fun _ => ⟨hv,hrg,zero_le_one⟩,by simp⟩
  obtain ⟨α,hα,hpush⟩ := pushClosedCone hx hy π hπ i hi C.cls hmem
  have hh := cone_nonneg hn.1 ((nefCurveCriterion _ (proj_comp hi hπ) hy _ hn.1).mp hn) hα
  rw [hpush _ _ (restrictLinear hres hA c)] at hh
  simpa only [Curve.cls,ite_eq_left (realAdd hd (realSmul hm.1 c))] using hh

end BCHM.BPF.Face
end
