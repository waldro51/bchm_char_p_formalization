module

public import BCHM.Session2.ResolutionFanChartEquations
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import Mathlib.Data.Set.Card

/-! On each cone retain the remaining parameters from the base.
Adjoin the coordinate parameters through the point and at most
one residue relation. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

variable {y : Y.S}

theorem Model.cone (h : Model D F a N) (y : Y.S) {n : ℕ}
    (s : Fin n → X.S.presheaf.stalk (a.f y))
    (hd : ringKrullDim (X.S.presheaf.stalk (a.f y)) = n)
    (hs : Ideal.span (Set.range s) = maximalIdeal _)
    (i j : Fin n) (hij : i ≠ j) (hy : a.f y ∈ D.S.locus ∩ D.A.locus)
    (hi : LocalEquation D.S.divisor (a.f y) (atField X (a.f y) (s i)))
    (hj : LocalEquation D.A.divisor (a.f y) (atField X (a.f y) (s j))) :
    ∃ (l : Fin m) (u v : Y.S.presheaf.stalk y) (Z : Set (Y.S.presheaf.stalk y)),
      Cone D F a y l u v ∧ Parameters Y y Z ∧
      (u ∈ maximalIdeal _ → u ∈ Z) ∧ (v ∈ maximalIdeal _ → v ∈ Z) ∧
      ∀ k, k ≠ i → k ≠ j → a.f.stalkMap y (s k) ∈ Z := by
  let f := (a.f.stalkMap y).hom
  obtain ⟨l,u,v,hc,he,he'⟩ := h.localChart y (s := s i) (t := s j) h.positive
    (powers hi N) (powers hj N)
  let r := F.v l.castSucc
  let p := F.v l.succ
  have hdet : det r p = 1 := F.regular l
  have hpos : r.1 ≠ 0 ∧ p.2 ≠ 0 := by
    have hh : 0 < (r.1:ℤ)*p.2 := by
      have hh : 0 < (r.1:ℤ)*p.2 - r.2*p.1 := show 0 < det r p by rw [hdet];exact one_pos
      exact (mul_nonneg (Int.natCast_nonneg r.2) (Int.natCast_nonneg p.1)).trans_lt (sub_pos.mp hh)
    exact ⟨fun h => by simp [h] at hh,fun h => by simp [h] at hh⟩
  have hcone : Cone D F a y l u v := by
    refine ⟨⟨?_,?_⟩,_,_,hi,hj,he,he'⟩
    · obtain ⟨_,_,hn,_⟩ := hi
      intro hu
      have ht : f (s i) = 0 := he.trans (by rw [hu,zero_pow hpos.1,zero_mul])
      exact hn (by rw [(map_eq_zero_iff _ (stalk_injective a y)).mp ht,map_zero])
    · obtain ⟨_,_,hn,_⟩ := hj
      intro hv
      have ht : f (s j) = 0 := he'.trans (by rw [hv,zero_pow hpos.2,mul_zero])
      exact hn (by rw [(map_eq_zero_iff _ (stalk_injective a y)).mp ht,map_zero])
  let w := s '' ({i,j} : Set (Fin n))ᶜ
  have hw : w.Finite := (Set.toFinite _).image s
  have hsize : w.ncard ≤ n-2 := by
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.ncard_compl,Set.ncard_pair hij,Nat.card_eq_fintype_card,Fintype.card_fin]
  have hm (k) : s k ∈ maximalIdeal _ := by rw [← hs];exact Ideal.mem_span_range_self
  have hwm : w ⊆ (maximalIdeal (X.S.presheaf.stalk (a.f y)) : Set _) := by rintro x ⟨k,_,rfl⟩;exact hm k
  have hb (a b : Y.S.presheaf.stalk y)
      (hi : ∃ i' j' : ℕ, f (s i) = a^i'*b^j') (hj : ∃ i' j' : ℕ, f (s j) = a^i'*b^j') :
      Axes f a b w := by
    refine ⟨hwm,hs.ge.trans (Ideal.span_mono ?_)⟩
    rintro _ ⟨k,rfl⟩
    by_cases hki : k = i
    · subst k
      exact Or.inr ⟨hm _,hi⟩
    by_cases hkj : k = j
    · subst k
      exact Or.inr ⟨hm _,hj⟩
    exact Or.inl ⟨k,by simp [hki,hkj],rfl⟩
  have hn : 2 ≤ n := by omega
  have ho (Z : Set (Y.S.presheaf.stalk y)) (hz : f '' w ⊆ Z) (k) (hki : k ≠ i) (hkj : k ≠ j) :
      f (s k) ∈ Z := hz ⟨_,⟨k,by simp [hki,hkj],rfl⟩,rfl⟩
  by_cases hu : IsUnit u
  · have hv : v ∈ maximalIdeal _ := fun hv =>
      hm i ((isUnit_map_iff f _).mp (he.symm ▸ ((hu.pow _).mul (hv.pow _))))
    obtain ⟨Z,hZ,hv',hu',hz⟩ := chart_parameters h y hy hw hd hn hsize hc.swap
      (hb v u ⟨_,_,he.trans (mul_comm _ _)⟩ ⟨_,_,he'.trans (mul_comm _ _)⟩) hv
    exact ⟨l,u,v,Z,hcone,hZ,hu',fun _ => hv',ho Z hz⟩
  obtain ⟨Z,hZ,hu',hv',hz⟩ := chart_parameters h y hy hw hd hn hsize hc
    (hb u v ⟨_,_,he⟩ ⟨_,_,he'⟩) hu
  exact ⟨l,u,v,Z,hcone,hZ,fun _ => hu',hv',ho Z hz⟩

end BCHM.Comparison.FanBlowup
end
end

