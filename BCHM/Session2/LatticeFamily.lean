module

public import BCHM.Session2.LatticeConductor
public import BCHM.Session2.LatticeIdeal
public import BCHM.Session2.LatticeDivisor
public import BCHM.Session2.LatticeCut
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Finite sums of coherent fractional sheaves in the common rational
function field. A single vanishing for the relations among their sections
allows one to sum the global images after an ample twist. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
variable {k : Type u} [Field k] {X : Variety k} {r l : ℕ}
    {x : X.S} {D H : Divisor X}

theorem mapFamily (M : Lattice X r) (τ : (Fin r → X.F) →ₗ[X.F] (Fin l → X.F)) :
    ∃ N : Lattice X l, ∀ y, N.stalk y = τ '' M.stalk y := by
  refine ⟨⟨fun y => τ '' M.stalk y,?_⟩,fun y => rfl⟩
  intro y
  obtain ⟨U,m,b,hy,h⟩ := M.finite y
  refine ⟨U,m,τ ∘ b,hy,fun z hz v => ?_⟩
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨c,hc,rfl⟩ := (h z hz w).mp hw
    exact ⟨c,hc,by simp only [map_sum,map_smul,Function.comp_apply]⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨_,(h z hz _).mpr ⟨c,hc,rfl⟩,by simp only [map_sum,map_smul,Function.comp_apply]⟩

def family (M : Fin l → Lattice X 1) : Lattice X l where
  stalk x := {v | ∀ i, (fun _ => v i) ∈ (M i).stalk x}
  finite := by
    intro x
    choose V m b hx hb using fun i => (M i).finite x
    let U : X.S.Opens := ⟨⋂ i, (V i : Set X.S),isOpen_iInter_of_finite (fun i => (V i).isOpen)⟩
    let e := Fintype.equivFin (Σ i, Fin (m i))
    let g (p : Σ i, Fin (m i)) (j : Fin l) := if j = p.1 then b p.1 p.2 0 else 0
    have h (c : Fin (Fintype.card (Σ i, Fin (m i))) → X.F) (i : Fin l) :
        (∑ j, c j • g (e.symm j)) i = ∑ j, c (e ⟨i,j⟩) * b i j 0 := by
      rw [← e.sum_comp,Fintype.sum_sigma]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,g,Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hn
        simp [Ne.symm hn]
      · simp
    refine ⟨U,_,g ∘ e.symm,Set.mem_iInter.mpr hx,fun y hy v => ?_⟩
    constructor
    · intro hv
      choose c hc he using fun i => (hb i y (Set.mem_iInter.mp hy i) _).mp (hv i)
      let d (p) := c (e.symm p).1 (e.symm p).2
      refine ⟨d,fun _ => hc _ _,?_⟩
      funext i
      rw [Function.comp_def,h]
      have hd (j : Fin (m i)) : d (e ⟨i,j⟩) = c i j := by
        dsimp only [d]; rw [Equiv.symm_apply_apply]
      simpa only [hd,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun (he i) 0
    · rintro ⟨c,hc,rfl⟩ i
      apply (hb i y (Set.mem_iInter.mp hy i) _).mpr
      refine ⟨fun j => c (e ⟨i,j⟩),fun _ => hc _,?_⟩
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simpa only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h c i

def totalMap (X : Variety k) (l : ℕ) : (Fin l → X.F) →ₗ[X.F] (Fin 1 → X.F) where
  toFun z _ := ∑ i, z i
  map_add' a b := by funext i; simp [Finset.sum_add_distrib]
  map_smul' s a := by funext i; simp [Finset.mul_sum]

theorem totalStalk (M : Fin l → Lattice X 1) (s : X.F) :
    (fun _ => s) ∈ totalMap X l '' (family M).stalk x ↔
      ∃ z : Fin l → X.F, (∀ i, (fun _ => z i) ∈ (M i).stalk x) ∧ s = ∑ i, z i := by
  exact ⟨fun ⟨z,h,hz⟩ => ⟨z,h,(congrFun hz 0).symm⟩,
    fun ⟨z,h,hz⟩ => ⟨z,h,funext (fun _ => hz.symm)⟩⟩

theorem contains (M : Fin l → Lattice X 1) (i : Fin l) :
    (M i).stalk x ⊆ totalMap X l '' (family M).stalk x := by
  intro v hv
  have he : (fun _ : Fin 1 => v 0) = v := funext fun _ => congrArg v (Subsingleton.elim _ _)
  rw [← he,totalStalk]
  refine ⟨fun j => if j = i then v 0 else 0,fun j => ?_,by simp⟩
  by_cases hij : j = i
  · subst j; simp only [ite_true,he]; exact hv
  · simp only [ite_eq_right hij]
    exact (M j).zero _

theorem liftSum (hx : IsNormal X.S) (hc : Cartier H) (M : Fin l → Lattice X 1)
    (N : Lattice X 1) (hN : ∀ y, N.stalk y = totalMap X l '' (family M).stalk y)
    (hz : H1Zero ((family M).cut (LinearMap.ker (totalMap X l))) H)
    {s : X.F} (hs : s ∈ IdealSections ((divisorial hx D).conductor N) (D+H)) :
    ∃ z : Fin l → X.F, (∀ i y, Twist (M i) H y (fun _ => z i)) ∧ s = ∑ i, z i := by
  have hloc (x : X.S) : ∃ v, Twist (family M) H x v ∧ totalMap X l v = (fun _ => s) := by
    obtain ⟨t,ht⟩ := eqnAt hc x
    have h : (fun _ => t*s) ∈ N.stalk x := by
      obtain ⟨m,a,b,h,rfl⟩ := hs x
      have he : (fun _ : Fin 1 => t * ∑ i, a i * b i) =
          ∑ i, a i • (fun _ : Fin 1 => t*b i) := by
        funext j
        simp only [Finset.sum_apply,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      rw [he]
      exact N.sum _ fun i => (divisorial hx D).conductorActs N (h i).1 _
        ((localShift ht).mp (h i).2)
    rw [hN] at h
    obtain ⟨v,hv,he⟩ := h
    refine ⟨t⁻¹ • v,?_,?_⟩
    · rwa [twist_iff _ hx ht,smul_inv_smul₀ (eqn_ne ht)]
    rw [map_smul,he]
    exact funext fun _ => inv_mul_cancel_left₀ (eqn_ne ht) _
  obtain ⟨v,hv,he⟩ := (family M).lift hx hc (totalMap X l) hz _ hloc
  refine ⟨v,fun i y => ?_,(congrFun he 0).symm⟩
  obtain ⟨t,ht⟩ := eqnAt hc y
  rw [twist_iff _ hx ht]
  exact ((twist_iff _ hx ht).mp (hv y)) i

end BCHM.Comparison.Lattice
end
