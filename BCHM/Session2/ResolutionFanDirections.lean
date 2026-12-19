module

public import BCHM.Session2.ResolutionFanExceptional
import BCHM.Divisors
import BCHM.Session3.Frames
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring

/-! A transformed binomial ratio has constant sign of order on
a neighbourhood. This separates nonadjacent rays and supplies
Cartier equations for the positive part of the determinant. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

theorem multiple {E : Prime Y} {P : Divisor X} {x : ℝ}
    (h : PullbackCoeff a P E x) (n : ℕ) :
    PullbackCoeff a (n • P) E ((n:ℝ)*x) := by
  have hz : PullbackCoeff a 0 E 0 :=
    ⟨⊤,0,Fin.elim0,Fin.elim0,trivial,fun i => i.elim0,by simp,by simp⟩
  simpa only [zero_add,Nat.cast_smul_eq_nsmul] using hz.add_smul h n

theorem regularRatio {y : Y.S} {x z : Y.S.presheaf.stalk y} (hx : x ≠ 0)
    (h : x ∣ z) : Reg y (algebraMap _ Y.S.functionField z / algebraMap _ Y.S.functionField x) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u,by rw [map_mul,mul_div_cancel_left₀ _ (Scheme.algebraMap_functionField_ne_zero hx)]⟩

theorem signOpen {y : Y.S} {z : Y.F} (hz : z ≠ 0) (hr : Reg y z) :
    ∃ U : Y.S.Opens, y ∈ U ∧ ∀ P : Prime Y, P.val ∈ U → 0 ≤ ord P z := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨U,hu,t,ht⟩ := Y.S.presheaf.exists_germ_eq r
  have : Nonempty U := ⟨⟨y,hu⟩⟩
  have he := (Y.S.algebraMap_germ_eq_germToFunctionField hu t).symm.trans
    ((congrArg (algebraMap _ Y.S.functionField) ht).trans hr)
  refine ⟨U,hu,fun P hp => ?_⟩
  rw [← Y.S.algebraMap_germ_eq_germToFunctionField hp] at he
  rw [← he]
  exact Scheme.ord_algebraMap_nonneg (fun h => hz (by rw [← he,h,map_zero]))

theorem twoSigns {y : Y.S} {z : Y.F} (hz : z ≠ 0) (hr : Reg y z ∨ Reg y z⁻¹) :
    ∃ U : Y.S.Opens, y ∈ U ∧
      ((∀ P : Prime Y, P.val ∈ U → 0 ≤ ord P z) ∨
       (∀ P : Prime Y, P.val ∈ U → ord P z ≤ 0)) := by
  rcases hr with h|h
  · obtain ⟨U,hU,hr⟩ := signOpen hz h
    exact ⟨U,hU,Or.inl hr⟩
  obtain ⟨U,hU,hr⟩ := signOpen (inv_ne_zero hz) h
  exact ⟨U,hU,Or.inr fun P hP => by simpa [ord] using hr P hP⟩

theorem Model.direction (h : Model D F a N) (y : Y.S) (i : Fin (m+1)) :
    ∃ (U : Y.S.Opens) (z : Y.F), y ∈ U ∧ z ≠ 0 ∧
      ((∀ P : Prime Y, P.val ∈ U → 0 ≤ ord P z) ∨
       (∀ P : Prime Y, P.val ∈ U → ord P z ≤ 0)) ∧
      ∀ (P : Prime Y), P.val ∈ U → ∀ r : Ray, Weight D a P r →
        ord P z = (N:ℤ) * det r (F.v i) := by
  have hx := D.dlt.1.2.1.1
  obtain ⟨s,hs,hs',_⟩ := valueInRing hx h.first (a.f y)
  obtain ⟨t,ht,ht',_⟩ := valueInRing hx h.second (a.f y)
  let f := (a.f.stalkMap y).hom
  let u := f s^(F.v i).2
  let v := f t^(F.v i).1
  have hu : u ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff _ (stalk_injective a y)).mpr hs')
  have hv : v ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff _ (stalk_injective a y)).mpr ht')
  let j := algebraMap (Y.S.presheaf.stalk y) Y.S.functionField
  let z := j u / j v
  have hju : j u ≠ 0 := Scheme.algebraMap_functionField_ne_zero hu
  have hjv : j v ≠ 0 := Scheme.algebraMap_functionField_ne_zero hv
  have hz : z ≠ 0 := div_ne_zero hju hjv
  have hreg : Reg y z ∨ Reg y z⁻¹ := by
    have hi := h.charts y s t 1 (by rwa [pow_one]) (by rwa [pow_one])
    have he := Simple.of_prod (I := fun i => binomial s t 1 (F.v i)) hi.1 i
    rw [binomial,pow_one,pow_one,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
      map_pow,map_pow] at he
    rcases he.divide with h|h
    · right
      rw [show z = j u / j v from rfl,inv_div]
      exact regularRatio hu h
    exact Or.inl (regularRatio hv h)
  obtain ⟨U,hU,hU'⟩ := twoSigns hz hreg
  obtain ⟨V,hV,hs⟩ := hs
  obtain ⟨W,hW,ht⟩ := ht
  refine ⟨U ⊓ (a.f ⁻¹ᵁ (V ⊓ W)),z,⟨hU,hV,hW⟩,hz,
    hU'.imp (fun h P hp => h P hp.1) (fun h P hp => h P hp.1),fun P hP r hr => ?_⟩
  have he := (hs.pullCoeff a P hP.2.1).unique (multiple hr.1 N) hx
  have he' := (ht.pullCoeff a P hP.2.2).unique (multiple hr.2 N) hx
  have hs' : ord P (j (f s)) = (N:ℤ)*r.1 := by
    unfold f j
    rw [a.pull_stalk]
    exact_mod_cast he
  have ht' : ord P (j (f t)) = (N:ℤ)*r.2 := by
    unfold f j
    rw [a.pull_stalk]
    exact_mod_cast he'
  unfold z ord
  rw [Scheme.ord_div _ hju hjv]
  unfold u v
  unfold ord at hs' ht'
  rw [map_pow,map_pow,Scheme.ord_pow,Scheme.ord_pow,hs',ht',det]
  ring

theorem Model.separate (h : Model D F a N) {i j : Fin (m+1)} (hij : i.val+1 < j.val)
    {P Q : Prime Y} (hp : Weight D a P (F.v i)) (hq : Weight D a Q (F.v j)) :
    Disjoint P.locus Q.locus := by
  let l : Fin (m+1) := ⟨i.val+1,hij.trans j.isLt⟩
  have hi : i < l := Nat.lt_succ_self _
  have hj : l < j := hij
  have hh : 0 < (N:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h.positive
  apply Set.disjoint_left.mpr
  intro y hy hy'
  obtain ⟨U,z,hU,_,hz,he⟩ := h.direction y l
  have hm := (show P.val ⤳ y from specializes_iff_mem_closure.mpr hy).mem_open U.isOpen hU
  have hm' := (show Q.val ⤳ y from specializes_iff_mem_closure.mpr hy').mem_open U.isOpen hU
  rcases hz with h|h
  · have hn := h Q hm'
    rw [he _ hm' _ hq,show det (F.v j) (F.v l) = -det (F.v l) (F.v j) by unfold det;ring,
      mul_neg,neg_nonneg] at hn
    exact (mul_pos hh (FanBase.positive F _ _ hj)).not_ge hn
  have hn := h P hm
  rw [he _ hm _ hp] at hn
  exact (mul_pos hh (FanBase.positive F _ _ hi)).not_ge hn

end BCHM.Comparison.FanBlowup
end
end

