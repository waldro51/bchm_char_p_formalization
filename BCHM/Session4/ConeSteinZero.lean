module

public import BCHM.Session4.ConeVector
public import BCHM.Session4.ConeFinite
public import BCHM.Session4.ConeSteinGraph

/-! The common zeros of homogeneous generators are exactly the zero vectors. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Line

variable {X N : Scheme.{u}} {K : Type u} [Field K] (L : Line X)

/-- Zero in some local trivialization of the line. -/
def ZeroVector (a : Spec (.of K) ⟶ L.total) : Prop :=
  ∃ (i : L.I) (y : Spec (.of K) ⟶ X) (h : ∀ z, y z ∈ L.V i),
    L.atVector i y h 0 = a

theorem zeroVector_atVector (i : L.I) (y : Spec (.of K) ⟶ X) (h : ∀ z, y z ∈ L.V i) :
    L.ZeroVector (L.atVector i y h 0) :=
  ⟨i,y,h,rfl⟩

theorem zeroVector_atVector_iff (i : L.I) (y : Spec (.of K) ⟶ X) (h : ∀ z, y z ∈ L.V i)
    (t : Γ(Spec (.of K),⊤)) : L.ZeroVector (L.atVector i y h t) ↔ t = 0 := by
  constructor
  · rintro ⟨j,u,hu,he⟩
    have hy : u = y := by
      rw [← L.atVector_proj j u hu 0, he, L.atVector_proj]
    subst u
    rw [L.atVector_change j i y hu h, zero_mul] at he
    exact L.atVector_injective i y h he.symm
  · rintro rfl
    exact L.zeroVector_atVector i y h

theorem not_zeroVector_atVector_one (i : L.I) (y : Spec (.of K) ⟶ X)
    (h : ∀ z, y z ∈ L.V i) : ¬ L.ZeroVector (L.atVector i y h 1) :=
  fun he => one_ne_zero ((L.zeroVector_atVector_iff i y h 1).mp he)

theorem zeroVector_mapTotal_iff (g : N ⟶ X) (a : Spec (.of K) ⟶ (L.pull g).total) :
    L.ZeroVector (a ≫ L.mapTotal g) ↔ (L.pull g).ZeroVector a := by
  let y := a ≫ (L.pull g).proj
  let z : Spec (.of K) := Nonempty.some inferInstance
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show y z ∈ iSup (L.pull g).V by
    rw [(L.pull g).cover]; exact trivial)
  have h : ∀ w, y w ∈ (L.pull g).V i := fun w => (Subsingleton.elim z w) ▸ hi
  obtain ⟨t,ht,_⟩ := (L.pull g).existsUnique_atVector i y h a rfl
  rw [← ht, (L.pull g).zeroVector_atVector_iff]
  erw [L.atVector_mapTotal i g y h t, L.zeroVector_atVector_iff]

variable {m : ℕ} {ι : Type u}

/-- The ideal of the common zeros of a family of homogeneous functions. -/
def zeroIdeal (s : ι → PatchSection L (𝟙 X) m) : Ideal Γ(L.total,⊤) :=
  Ideal.span (Set.range fun j => L.eval (s j))

theorem zeroIdeal_iff (s : ι → PatchSection L (𝟙 X) m) (hm : 0 < m)
    (hs : ∀ x : X, ∃ j, (s j).NonzeroAt x) (a : Spec (.of K) ⟶ L.total) :
    L.zeroIdeal s ≤ RingHom.ker (ConeStein.point a) ↔ L.ZeroVector a := by
  rw [zeroIdeal,Ideal.span_le]
  constructor
  · intro H
    let y := a ≫ L.proj
    let z : Spec (.of K) := Nonempty.some inferInstance
    obtain ⟨j,i,hi,hu⟩ := hs (y z)
    have h : ∀ w, y w ∈ X.basicOpen ((s j).coeff i) := by
      intro w
      rw [Subsingleton.elim w z]
      exact (X.mem_basicOpen ((s j).coeff i) (y z) ⟨trivial,hi⟩).mpr hu
    let h' : ∀ w, y w ∈ L.V i := fun w => (X.basicOpen_le _ (h w)).2
    have hunit := Cone.isUnit_localCoeff (s j) i y h
    obtain ⟨t,ht,_⟩ := L.existsUnique_atVector i y h' a rfl
    have hz := RingHom.mem_ker.mp (H (Set.mem_range_self j))
    change (Scheme.ΓSpecIso (.of K)).hom (a.appTop (L.eval (s j))) = 0 at hz
    have hv : a.appTop (L.eval (s j)) = 0 :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).1
        (hz.trans (map_zero _).symm)
    rw [← ht,L.atVector_eval] at hv
    rw [← ht,L.zeroVector_atVector_iff]
    exact eq_zero_of_pow_eq_zero (hunit.mul_right_eq_zero.mp hv)
  · rintro ⟨i,y,h,rfl⟩ _ ⟨j,rfl⟩
    apply RingHom.mem_ker.mpr
    change (Scheme.ΓSpecIso (.of K)).hom ((L.atVector i y h 0).appTop (L.eval (s j))) = 0
    rw [L.atVector_eval,zero_pow hm.ne',mul_zero,map_zero]

variable (g : N ⟶ X) (s : ι → PatchSection (L.pull g) (𝟙 N) m)

theorem zeroIdeal_mapTotal_iff (hm : 0 < m) (hs : ∀ x : N, ∃ j, (s j).NonzeroAt x)
    (a : Spec (.of K) ⟶ (L.pull g).total) :
    (L.pull g).zeroIdeal s ≤ RingHom.ker (ConeStein.point a) ↔
      L.ZeroVector (a ≫ L.mapTotal g) :=
  ((L.pull g).zeroIdeal_iff s hm hs a).trans (L.zeroVector_mapTotal_iff g a).symm

theorem zeroIdeal_stable {k : Type u} [Field k] {P : Scheme.{u}}
    (hm : 0 < m) (hs : ∀ x : N, ∃ j, (s j).NonzeroAt x)
    (b : P ⟶ Spec (.of k)) [LocallyOfFiniteType b] [IsAffine P]
    (f : (L.pull g).total ⟶ P) [IsProper f] [IsFinite (L.mapTotal g)] :
    (ConeStein.graph b f (L.mapTotal g)).Stable ((L.pull g).zeroIdeal s) := by
  intro K _ _ x y h
  obtain ⟨a,a',he,rfl,rfl⟩ := (ConeStein.edge_iff b f (L.mapTotal g) x y).mp h
  rw [L.zeroIdeal_mapTotal_iff g s hm hs, L.zeroIdeal_mapTotal_iff g s hm hs, he]
  exact id

end BCHM.BPF.Line
end
