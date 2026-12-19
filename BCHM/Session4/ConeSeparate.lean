module

public import BCHM.Session4.ConeOrbits
public import BCHM.Session4.ConeSteinDescent
public import BCHM.Session4.OrbitSeparation

/-! Separation on a finite quotient of a scheme proper over an affine.
The quotient is not assumed affine. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
universe u
namespace BCHM.BPF.ConeStein
variable {k K : Type u} [Field k] [Field K] {E T P Y : Scheme.{u}}

/-- Lift a geometric point to a point with values in the same field. -/
theorem liftFinite [IsAlgClosed K] (v : E ⟶ T) [IsFinite v] [Surjective v]
    (y : Spec (.of K) ⟶ T) : ∃ a : Spec (.of K) ⟶ E, a ≫ v = y := by
  let W := pullback v y
  let p : W ⟶ Spec (.of K) := pullback.snd v y
  have : Nonempty W := by
    obtain ⟨x,_⟩ := p.surjective (Nonempty.some inferInstance)
    exact ⟨x⟩
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := W)) isOpen_univ.isLocallyClosed
  let r := W.fromSpecResidueField x
  have : IsIso (r ≫ p) := by
    rw [show r ≫ p = _ from (SpecMap_residueFieldIsoBase_inv p x hx).symm]
    infer_instance
  refine ⟨inv (r ≫ p) ≫ r ≫ pullback.fst v y,?_⟩
  rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc r,
    IsIso.inv_hom_id_assoc]

theorem separate [IsAlgClosed K] {p : ℕ} [CharP k p] (hp : p.Prime)
    (b : P ⟶ Spec (.of k)) [LocallyOfFiniteType b] [IsAffine P]
    (f : E ⟶ P) [IsProper f] (v : E ⟶ T) [IsFinite v] [Surjective v]
    (a : T ⟶ Spec (.of k)) [LocallyOfFiniteType a] (ha : v ≫ a = f ≫ b)
    [IsAffine Y] (h : T ⟶ Y) (hh : FibreMaps h)
    (Z : Ideal Γ(E,⊤)) (hZ : (graph b f v).Stable Z)
    (y y₀ : Spec (.of K) ⟶ T)
    (hy : ∀ c : Spec (.of K) ⟶ E, c ≫ v = y → ¬ Z ≤ RingHom.ker (point c))
    (hy₀ : ∀ c : Spec (.of K) ⟶ E, c ≫ v = y₀ → Z ≤ RingHom.ker (point c)) :
    ∃ t : Γ(T,⊤), point y t ≠ 0 ∧ point y₀ t = 0 := by
  obtain ⟨c,hc⟩ := liftFinite v y
  obtain ⟨d,hd⟩ := liftFinite v y₀
  have : CompactSpace E := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : CompactSpace T := v.surjective.compactSpace v.continuous
  have : Nontrivial Γ(E,⊤) := ⟨⟨0,1,fun he => zero_ne_one
    ((map_zero (point c)).symm.trans ((congrArg (point c) he).trans (map_one (point c))))⟩⟩
  let := (baseMap b f).toAlgebra
  have : Algebra.FiniteType k Γ(E,⊤) := finiteType b f
  have := noetherian b f
  have := finiteDim b f
  have hp' : (p : Γ(E,⊤)) = 0 := by
    rw [← map_natCast (baseMap b f),CharP.cast_eq_zero k p,map_zero]
  obtain ⟨s,hs,hzero,hne⟩ := Orbit.Graph.separate (k := k) (G := graph b f v) hp hp'
    (baseMap_eq b f v ⟨a,ha⟩) (finiteOrbits b f v h hh) hZ (hy c hc)
  obtain ⟨e,t,ht⟩ := descend hp a v v.surjective s hs
  refine ⟨t,?_,?_⟩
  · rw [← hc,point_comp,RingHom.comp_apply]
    change point c (v.appTop t) ≠ 0
    rw [ht,map_pow]
    exact pow_ne_zero _ hne
  · rw [← hd,point_comp,RingHom.comp_apply]
    change point d (v.appTop t) = 0
    rw [ht,map_pow,hzero _ (hy₀ d hd),zero_pow (pow_ne_zero _ hp.ne_zero)]

end BCHM.BPF.ConeStein
end
