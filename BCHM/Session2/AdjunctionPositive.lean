module
public import BCHM.Session2.AdjunctionFraction
import BCHM.Session3.Rational
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! An effective real combination of principal equations has
nonnegative restriction to a branch. Rational separation of the
finitely many order values reduces the assertion to a single regular
function. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}
  {ν : Normalization P Y} {x : X.S} {D E : Divisor X} {G H : Divisor Y}

theorem LocalRestriction.zero : LocalRestriction ν x 0 0 :=
  ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,
    fun _ _ => by simp,fun _ _ => by simp⟩

theorem LocalRestriction.smul (h : LocalRestriction ν x D G) (r : ℝ) :
    LocalRestriction ν x (r • D) (r • G) := by
  obtain ⟨m,c,t,s,ht,hd,hg⟩ := h
  refine ⟨m,fun i => r*c i,t,s,ht,?_,?_⟩
  · intro R hR
    simp only [Finsupp.smul_apply,smul_eq_mul,hd R hR,Finset.mul_sum,mul_assoc]
  intro R hR
  simp only [Finsupp.smul_apply,smul_eq_mul,hg R hR,Finset.mul_sum,mul_assoc]

theorem LocalRestriction.add (h : LocalRestriction ν x D G) (h' : LocalRestriction ν x E H) :
    LocalRestriction ν x (D+E) (G+H) := by
  simpa using h.sub (h'.smul (-1))

theorem LocalRestriction.localEquation {t : X.F} {s : Y.F}
    (h : LocalEquation D x t) (hr : RestrictsFunction ν.ι t s)
    (hg : Principal G s) : LocalRestriction ν x D G := by
  obtain ⟨U,hx,ht,he⟩ := h
  refine ⟨1,fun _ => 1,fun _ => t,fun _ => s,fun _ => ⟨ht,hr,hg.1⟩,?_,?_⟩
  · intro R hR
    simpa using he R (hR.mem_open U.isOpen hx)
  intro R _
  simpa using hg.2 R

theorem LocalRestriction.nonnegative (hx : IsNormal X.S) (Q : Prime Y)
    (h : LocalRestriction ν (ν.ι Q.val) D G)
    (he : ∀ R : Prime X, R.val ⤳ ν.ι Q.val → 0 ≤ D R) : 0 ≤ G Q := by
  obtain ⟨m,c,t,s,ht,hd,hg⟩ := h
  by_contra! hn
  let S := insert (-G Q) ((D.support.image D).filter (0 < ·))
  have hs : ∀ z ∈ S, 0 < z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|h
    · exact neg_pos.mpr hn
    exact (Finset.mem_filter.mp h).2
  obtain ⟨φ,n,hφ,hm⟩ := integerFunctional c S hs
  let t' := ∏ i, t i ^ n i
  let s' := ∏ i, s i ^ n i
  have ht' : t' ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (ht i).1)
  have hs' : s' ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (ht i).2.2)
  have hr : RestrictsFunction ν.ι t' s' :=
    restrictProd t s (fun i => (ht i).2.1) (fun i => (ht i).2.2) n _
  have hloc : Local 0 (ν.ι Q.val) t' := by
    refine .inr (fun R hR => ?_)
    have hφ' : 0 ≤ φ (D R) := by
      rcases (he R hR).eq_or_lt with ha | ha
      · simp [← ha]
      exact (hφ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨R,Finsupp.mem_support_iff.mpr ha.ne',rfl⟩,ha⟩))).le
    rw [hd R hR,integralOrder c φ n hm t (fun i => (ht i).1) R] at hφ'
    rw [Finsupp.zero_apply,add_zero]
    exact_mod_cast hφ'
  obtain ⟨u,hu⟩ := regOfLocal hx hloc
  have hres := Session1.restrict_germ ν.ι Q.val u
  rw [hu] at hres
  have hzero : 0 ≤ ord Q s' := by
    have heq := restrictUnique hr hres
    have hu0 : ν.ι.stalkMap Q.val u ≠ 0 := fun h => hs' (by rw [heq,h,map_zero])
    rw [heq]
    exact Scheme.ord_algebraMap_nonneg hu0
  have hneg := hφ (-G Q) (Finset.mem_insert_self _ _)
  rw [map_neg,hg Q rfl,integralOrder c φ n hm s (fun i => (ht i).2.2) Q] at hneg
  exact (not_lt_of_ge (show (0:ℚ) ≤ ord Q s' by exact_mod_cast hzero)) (neg_pos.mp hneg)

theorem LocalRestriction.unique (hx : IsNormal X.S) (Q : Prime Y)
    (h : LocalRestriction ν (ν.ι Q.val) D G)
    (h' : LocalRestriction ν (ν.ι Q.val) D H) : G Q = H Q := by
  obtain ⟨_,c,t,s,ht,hd,hg⟩ := h.sub h'
  have he := relationOrder hx c Q t s ht (by intro R hR; rw [← hd R hR,sub_self,Finsupp.zero_apply])
  exact sub_eq_zero.mp ((hg Q rfl).trans he)

theorem LocalRestriction.bound (hx : IsNormal X.S) (Q : Prime Y)
    (h : LocalRestriction ν (ν.ι Q.val) D G) (he : 0 ≤ E)
    {z : Y.F} (hz : z ≠ 0) (hl : z ∈ LocalImage ν (D-E) (ν.ι Q.val)) :
    -(ord Q z : ℝ) ≤ G Q := by
  obtain ⟨u,hu,hr⟩ := hl
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hz (restrictUnique hr ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩)
  obtain ⟨M,hm,_⟩ := principalExists u hu0
  obtain ⟨N,hn,_⟩ := principalExists z hz
  have h' : LocalRestriction ν (ν.ι Q.val) M N :=
    .localEquation ⟨⊤,trivial,hu0,fun T _ => hm.2 T⟩ hr hn
  have hb := (h.add h').nonnegative hx Q (by
    intro R hR
    have h₁ := hu.resolve_left hu0 R hR
    rw [Finsupp.sub_apply] at h₁
    rw [Finsupp.add_apply,hm.2]
    linarith only [h₁, show 0 ≤ E R from he R])
  rw [Finsupp.add_apply,hn.2] at hb
  linarith only [hb]

end BCHM.Adjunction
end
