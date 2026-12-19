module

public import BCHM.Session2.ResolutionFanProjection
import BCHM.Divisors
import BCHM.Session3.Frames
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula

/-! The two primitive parameters at the generic crossing and
their maps to local rings over it. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

structure Pair (C : Crossing D) (s t : X.S.presheaf.stalk C.x) : Prop where
  first : LocalEquation D.S.divisor C.x (algebraMap _ X.S.functionField s)
  second : LocalEquation D.A.divisor C.x (algebraMap _ X.S.functionField t)
  span : Ideal.span {s,t} = maximalIdeal _

theorem pair (C : Crossing D) : ∃ s t, Pair C s t := by
  have hc : C.x ∈ D.S.locus ∩ D.A.locus := by rw [C.cut];exact subset_closure rfl
  obtain ⟨_,n,t,hn,ht,j,hj,he⟩ := C.snc
  let T := {P : Prime X // (D.S.divisor + D.A.divisor + D.B) P ≠ 0 ∧ C.x ∈ P.locus}
  let S : T := ⟨D.S,by simp [Prime.divisor,D.distinct.symm,D.floor.2.1],hc.1⟩
  let A : T := ⟨D.A,by simp [Prime.divisor,D.distinct,D.floor.2.2.1],hc.2⟩
  have hne : j S ≠ j A := fun e => D.distinct (congrArg Subtype.val (hj e))
  refine ⟨t (j S),t (j A),he S,he A,?_⟩
  have hn' : n = 2 := by
    rw [ringKrullDim_stalk_eq_coheight,C.codim] at hn
    exact_mod_cast hn.symm
  have he' : Set.range t = {t (j S), t (j A)} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      have : i = j S ∨ i = j A := by omega
      exact this.imp (congrArg t) (congrArg t)
    · rintro (rfl|rfl)
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
  rwa [he'] at ht

variable {C : Crossing D} {s t : X.S.presheaf.stalk C.x}

theorem Pair.axes (h : Pair C s t) :
    s ∈ maximalIdeal _ ∧ t ∈ maximalIdeal _ ∧ s ≠ 0 ∧ t ≠ 0 := by
  obtain ⟨_,_,hs,_⟩ := h.first
  obtain ⟨_,_,ht,_⟩ := h.second
  rw [← h.span]
  exact ⟨Ideal.subset_span (Set.mem_insert _ _),Ideal.subset_span (Set.mem_insert_of_mem _ rfl),
    fun h => hs (by rw [h,map_zero]),fun h => ht (by rw [h,map_zero])⟩

def centreMap (a : Modification Y X) {y : Y.S} {x : X.S} (e : a.f y = x) :
    X.S.presheaf.stalk x →+* Y.S.presheaf.stalk y := by
  subst x
  exact (a.f.stalkMap y).hom

instance centreMap.localHom {y : Y.S} {x : X.S} (e : a.f y = x) :
    IsLocalHom (centreMap a e) := by
  subst x
  exact inferInstanceAs (IsLocalHom (a.f.stalkMap _).hom)

theorem centreMap.comm {y : Y.S} {x : X.S} (e : a.f y = x) (s : X.S.presheaf.stalk x) :
    algebraMap _ Y.S.functionField (centreMap a e s) =
      a.pull (algebraMap _ X.S.functionField s) := by
  subst x
  exact a.pull_stalk _ _

theorem centreMap.inj {y : Y.S} {x : X.S} (e : a.f y = x) :
    Function.Injective (centreMap a e) := by
  subst x
  exact stalk_injective _ _

theorem centreMap.degree {E : Prime Y} {x : X.S} (e : a.f E.val = x)
    (hx : Order.coheight x = 2) :
    letI := (ResidueField.map (centreMap a e)).toAlgebra
    Algebra.trdeg (ResidueField (X.S.presheaf.stalk x)) (ResidueField (Y.S.presheaf.stalk E.val))
      ≠ 0 := by
  subst x
  have h := codimension a E.val
  let := (ResidueField.map (a.f.stalkMap E.val).hom).toAlgebra
  change Algebra.trdeg (ResidueField (X.S.presheaf.stalk (a.f E.val)))
    (ResidueField (Y.S.presheaf.stalk E.val)) ≠ 0
  intro he
  rw [hx,he,map_zero,zero_add,E.property] at h
  norm_num at h

theorem Model.over (h : Model D F a N) {y : Y.S} {x : X.S} (e : a.f y = x)
    (s t : X.S.presheaf.stalk x)
    (hs : LocalEquation D.S.divisor x (algebraMap _ X.S.functionField s))
    (ht : LocalEquation D.A.divisor x (algebraMap _ X.S.functionField t)) :
    Initial (centreMap a e) (total F s t N) := by
  subst x
  exact h.charts y s t N (powers hs _) (powers ht _)

theorem no_boundary (C : Crossing D) (Q : Prime X) (hq : C.x ∈ Q.locus) :
    D.B Q = 0 := by
  by_contra hn
  obtain ⟨_,n,t,hd,_,j,hj,he⟩ := C.snc
  have hc : C.x ∈ D.S.locus ∩ D.A.locus := by rw [C.cut];exact subset_closure rfl
  let T := {P : Prime X // (D.S.divisor + D.A.divisor + D.B) P ≠ 0 ∧ C.x ∈ P.locus}
  let S : T := ⟨D.S,by simp [Prime.divisor,D.distinct.symm,D.floor.2.1],hc.1⟩
  let A : T := ⟨D.A,by simp [Prime.divisor,D.distinct,D.floor.2.2.1],hc.2⟩
  have hS : D.S ≠ Q := fun e => hn (e ▸ D.floor.2.1)
  have hA : D.A ≠ Q := fun e => hn (e ▸ D.floor.2.2.1)
  let B : T := ⟨Q,by simp [Prime.divisor,hS,hA,hn],hq⟩
  have hne : j S ≠ j A := fun e => D.distinct (congrArg Subtype.val (hj e))
  have hS' : j S ≠ j B := fun e => hS (congrArg Subtype.val (hj e))
  have hA' : j A ≠ j B := fun e => hA (congrArg Subtype.val (hj e))
  rw [ringKrullDim_stalk_eq_coheight,C.codim] at hd
  have hn' : n = 2 := by exact_mod_cast hd.symm
  omega

end BCHM.Comparison.FanBlowup
end
end

