module

public import BCHM.Session2.ResolutionFanRealized
import BCHM.Session3.ParameterForms
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! A finite set of generators of the correct size gives the desired
regular parameters. The equations of distinct primes necessarily
pick out distinct generators. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

def Parameters (Y : Variety k) (y : Y.S) (Z : Set (Y.S.presheaf.stalk y)) : Prop :=
  Z.Finite ∧ Ideal.span Z = maximalIdeal _ ∧
    (Z.ncard : WithBot ℕ∞) ≤ ringKrullDim (Y.S.presheaf.stalk y)

theorem Parameters.snc {y : Y.S} {Z : Set (Y.S.presheaf.stalk y)}
    (h : Parameters Y y Z) {G : Divisor Y}
    (he : ∀ P : Prime Y, G P ≠ 0 → y ∈ P.locus →
      ∃ z ∈ Z, LocalEquation P.divisor y (algebraMap _ Y.S.functionField z)) :
    SNCAt G y := by
  obtain ⟨hf,hs,hd⟩ := h
  have hh : ((maximalIdeal (Y.S.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) ≤ Z.ncard := by
    rw [← hs]
    exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (R := Y.S.presheaf.stalk y) hf)
  have hr := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hh.trans hd)
  have hdim : ringKrullDim (Y.S.presheaf.stalk y) = Z.ncard :=
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal _).trans hh) hd
  let := hf.fintype
  let e : Fin Z.ncard ≃ Z := (Fintype.equivFinOfCardEq
    (show Fintype.card Z = Z.ncard from Nat.card_eq_fintype_card.symm)).symm
  let t : Fin Z.ncard → Y.S.presheaf.stalk y := fun i => (e i).val
  have ht : Set.range t = Z := by
    ext z
    exact ⟨fun ⟨i,hi⟩ => hi ▸ (e i).property,fun hz =>
      ⟨e.symm ⟨z,hz⟩,by simp [t]⟩⟩
  let T := {P : Prime Y // G P ≠ 0 ∧ y ∈ P.locus}
  have hm (P : T) : ∃ i, LocalEquation P.val.divisor y (algebraMap _ Y.S.functionField (t i)) := by
    obtain ⟨z,hz,he⟩ := he _ P.property.1 P.property.2
    obtain ⟨i,rfl⟩ := ht.symm ▸ hz
    exact ⟨i,he⟩
  choose j hj using hm
  refine ⟨hr,_,t,hdim,by rwa [ht],j,?_,hj⟩
  intro P Q e
  apply Subtype.ext
  by_contra hn
  obtain ⟨U,hU,_,hP⟩ := hj P
  obtain ⟨V,hV,_,hQ⟩ := hj Q
  have hp : P.val.val ⤳ y := specializes_iff_mem_closure.mpr P.property.2
  have he' := hP P.val (hp.mem_open U.isOpen hU)
  rw [e,← hQ P.val (hp.mem_open V.isOpen hV)] at he'
  simp [Prime.divisor,Ne.symm hn] at he'

theorem dim_count (a : Modification Y X) (y : Y.S) {n : ℕ}
    (hn : ringKrullDim (X.S.presheaf.stalk (a.f y)) = n)
    (hw : 2 ≤ n) {s : ℕ} (hs : s ≤ n - 2)
    (h : letI := (ResidueField.map (a.f.stalkMap y).hom).toAlgebra
      Algebra.trdeg (ResidueField (X.S.presheaf.stalk (a.f y))) (ResidueField (Y.S.presheaf.stalk y))
        ≤ 1) :
    letI := (ResidueField.map (a.f.stalkMap y).hom).toAlgebra
    ∃ r : ℕ, (r = 1 ∨ r = 0 ∧
      Algebra.trdeg (ResidueField (X.S.presheaf.stalk (a.f y))) (ResidueField (Y.S.presheaf.stalk y))
        ≠ 0) ∧ ((s+1+r:ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Y.S.presheaf.stalk y) := by
  let := (ResidueField.map (a.f.stalkMap y).hom).toAlgebra
  rw [ringKrullDim_stalk_eq_coheight,← WithBot.coe_natCast,WithBot.coe_inj,codimension a y] at hn
  rw [ringKrullDim_stalk_eq_coheight]
  rcases Cardinal.le_one_iff.mp h with h|h
  · rw [h,map_zero,zero_add] at hn
    refine ⟨1,Or.inl rfl,?_⟩
    rw [hn]
    exact_mod_cast (show s+1+1 ≤ n by omega)
  rw [h,map_one] at hn
  refine ⟨0,Or.inr ⟨rfl,h.symm ▸ one_ne_zero⟩,?_⟩
  have hle : (1:ℕ∞) + ((s + 1 + 0:ℕ):ℕ∞) ≤ 1 + Order.coheight y := by
    rw [hn]
    exact_mod_cast (show 1 + (s+1+0) ≤ n by omega)
  exact_mod_cast (ENat.add_le_add_iff_left (by simp : (1:ℕ∞) ≠ ⊤)).mp hle

theorem local_parameters (a : Modification Y X) (hnorm : IsNormal Y.S) (y : Y.S)
    (hdeg : letI := (ResidueField.map (a.f.stalkMap y).hom).toAlgebra
            Algebra.trdeg (ResidueField (X.S.presheaf.stalk (a.f y))) (ResidueField (Y.S.presheaf.stalk y))
              ≤ 1)
    {w : Set (X.S.presheaf.stalk (a.f y))} (hf : w.Finite)
    {n : ℕ} (hn : ringKrullDim (X.S.presheaf.stalk (a.f y)) = n)
    (hw : 2 ≤ n) (hs : w.ncard ≤ n-2)
    {u v : Y.S.presheaf.stalk y} (hc : Coordinates (a.f.stalkMap y).hom u v)
    (ha : Axes (a.f.stalkMap y).hom u v w) (hu : u ∈ maximalIdeal _) :
    ∃ Z, Parameters Y y Z ∧ u ∈ Z ∧ (v ∈ maximalIdeal _ → v ∈ Z) ∧
      (a.f.stalkMap y).hom '' w ⊆ Z := by
  let := (ResidueField.map (a.f.stalkMap y).hom).toAlgebra
  have := hnorm.stalk_normal y
  obtain ⟨r,hr,hd⟩ := dim_count a y hn hw hs hdeg
  have hr' : r = 1 ∨ r = 0 ∧ Free (a.f.stalkMap y).hom v := hr.imp_right (fun h => ⟨h.1,hc.free hu h.2⟩)
  have hg := (hc.regular ha hf hu r hr' hd).2
  obtain ⟨Z,hZ,hz,hu',hv',hw',he⟩ := ha.parameters hf hu hg r hr'
  exact ⟨Z,⟨hZ,he,le_trans (by exact_mod_cast hz) hd⟩,hu',hv',hw'⟩

theorem chart_parameters (h : Model D F a N) (y : Y.S)
    (hy : a.f y ∈ D.S.locus ∩ D.A.locus)
    {w : Set (X.S.presheaf.stalk (a.f y))} (hf : w.Finite)
    {n : ℕ} (hn : ringKrullDim (X.S.presheaf.stalk (a.f y)) = n)
    (hw : 2 ≤ n) (hs : w.ncard ≤ n-2)
    {u v : Y.S.presheaf.stalk y} (hc : Coordinates (a.f.stalkMap y).hom u v)
    (ha : Axes (a.f.stalkMap y).hom u v w) (hu : u ∈ maximalIdeal _) :
    ∃ Z, Parameters Y y Z ∧ u ∈ Z ∧ (v ∈ maximalIdeal _ → v ∈ Z) ∧
      (a.f.stalkMap y).hom '' w ⊆ Z := by
  exact local_parameters a h.normal y (h.degree y hy) hf hn hw hs hc ha hu

end BCHM.Comparison.FanBlowup
end
end

