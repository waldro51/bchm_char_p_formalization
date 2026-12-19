module

public import BCHM.Session3.GStepsGenerated
import BCHM.Session2.FoundationsGeometric
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Descent through the finite purely inseparable normalization of a
reduced prime. A single Frobenius power works on every open, so the
pulled back generators descend compatibly in all local frames. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open BPF
variable {k : Type u} [Field k] {Y X U : Variety k} {p : ℕ}

private theorem geometric_bijective (a : Modification Y X)
    [IsFinite a.f] (hi : UniversallyInjective a.f) (hs : Function.Surjective a.f)
    (K : Type u) [Field K] [IsAlgClosed K] :
    Function.Bijective (fun g : Spec (CommRingCat.of K) ⟶ Y.S => g ≫ a.f) := by
  have hi' : ∀ (F : Type u) [Field F],
      Function.Injective (fun g : Spec (.of F) ⟶ Y.S => g ≫ a.f) :=
    ((tfae_universallyInjective a.f).out 1 2).mp hi
  refine ⟨hi' K,fun g => ?_⟩
  let V : Scheme.{u} := pullback a.f g
  let v := pullback.snd a.f g
  have hv : LocallyOfFiniteType v := inferInstance
  have := LocallyOfFiniteType.jacobsonSpace v
  let t := genericPoint (Spec (CommRingCat.of K))
  obtain ⟨z,hz⟩ := hs (g t)
  obtain ⟨x,-,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := a.f) (g := g) z t hz
  obtain ⟨y,_,hy⟩ := nonempty_inter_closedPoints
    (show (Set.univ : Set V).Nonempty from ⟨x,trivial⟩) isClosed_univ.isLocallyClosed
  change IsClosed ({y} : Set V) at hy
  refine ⟨pointOfClosedPoint v y hy ≫ pullback.fst a.f g,?_⟩
  change (pointOfClosedPoint v y hy ≫ pullback.fst a.f g) ≫ a.f = g
  rw [Category.assoc,pullback.condition,← Category.assoc]
  exact (congrArg (· ≫ g) (pointOfClosedPoint_comp v y hy)).trans (Category.id_comp _)

private theorem normalization_powers [CharP k p] (hp : p.Prime) (a : Modification Y X)
    [IsFinite a.f] (hi : UniversallyInjective a.f) (hs : Function.Surjective a.f) :
    ∃ e : ℕ, ∀ V : X.S.Opens, ∀ b : Γ(Y.S, a.f ⁻¹ᵁ V),
      ∃ t, a.f.app V t = b^(p^e) := by
  have := X.compact
  choose W hw hx _ using fun x : X.S =>
    exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  obtain ⟨s,hcover⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (W x : Set X.S)) (fun x => (W x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  exact Foundations.allOpenPowers hp X.toSpec (geometric_bijective a hi hs)
    (fun i => ⟨W (e i),hw _⟩) (fun i => ⟨⟨_,hx (e i)⟩⟩) (fun x => by
      obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ x))
      obtain ⟨j,hj⟩ := e.surjective ⟨y,hy⟩
      exact ⟨j,by change x ∈ W (e j); rw [hj]; exact hxy⟩)

private theorem inj_stalk (a : Modification Y X) (y : Y.S) :
    Function.Injective (a.f.stalkMap y) := by
  intro r s he
  apply IsFractionRing.injective _ X.S.functionField
  apply a.pull.injective
  rw [← a.pull_stalk,← a.pull_stalk,he]

private theorem pull_germ_power (a : Modification Y X) (y : Y.S)
    (V : X.S.Opens) (hy : a.f y ∈ V) {q : ℕ} (t : Γ(X.S,V))
    (b : Γ(Y.S,a.f ⁻¹ᵁ V)) (he : a.f.app V t = b^q) :
    a.f.stalkMap y (X.S.presheaf.germ V (a.f y) hy t) =
      (Y.S.presheaf.germ (a.f ⁻¹ᵁ V) y hy b)^q := by
  rw [a.f.germ_stalkMap_apply V y hy t,he,map_pow]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem generates_of_power (a : Modification Y X)
    (hs : Function.Surjective a.f) (L : Line X.S) {n q : ℕ}
    (hpow : ∀ V : X.S.Opens, ∀ b : Γ(Y.S, a.f ⁻¹ᵁ V), ∃ t, a.f.app V t = b^q)
    (O : X.S.Opens) (h : Generates L a.f n (a.f ⁻¹ᵁ O)) :
    Generates L (𝟙 X.S) (n*q) O := by
  intro x hx
  obtain ⟨y,rfl⟩ := hs x
  obtain ⟨s,hc,j,hj,hu⟩ := h y hx
  let V (i : L.I) := O ⊓ L.V i
  choose t ht using fun i => hpow (V i) (s i)
  have hp (z : Y.S) (i : L.I) (hi : a.f z ∈ V i) :=
    pull_germ_power a z (V i) hi (t i) (s i) (ht i)
  refine ⟨t,?_,j,hj,?_⟩
  · intro i l w hw hi hl
    obtain ⟨z,rfl⟩ := hs w
    rw [Scheme.Hom.stalkMap_id]
    apply inj_stalk a z
    change a.f.stalkMap z (X.S.presheaf.germ (V i) (a.f z) ⟨hw,hi⟩ (t i)) =
      a.f.stalkMap z ((X.S.presheaf.germ (L.V i ⊓ L.V l) (a.f z) ⟨hi,hl⟩ (L.u i l).val)^(n*q) *
        X.S.presheaf.germ (V l) (a.f z) ⟨hw,hl⟩ (t l))
    rw [map_mul,map_pow,hp,hp,pow_mul,← mul_pow]
    exact congrArg (fun u => u^q) (hc i l z hw hi hl)
  · apply (isUnit_map_iff (a.f.stalkMap y).hom _).mp
    change IsUnit (a.f.stalkMap y (X.S.presheaf.germ (V j) (a.f y) hj (t j)))
    rw [hp]
    exact hu.pow q

theorem finiteUniversalDescend [CharP k p] (hp : p.Prime) (a : Modification Y X)
    [IsFinite a.f] (hi : UniversallyInjective a.f) (hs : Function.Surjective a.f)
    (π : X.S ⟶ U.S) (L : Line X.S) (hg : SemiPull π L a.f) :
    SemiPull π L (𝟙 X.S) := by
  obtain ⟨e,he⟩ := normalization_powers hp a hi hs
  obtain ⟨m,hm,hgen⟩ := hg
  refine ⟨m*p^e,Nat.mul_pos hm (pow_pos hp.pos _),fun V => ?_⟩
  rw [Category.id_comp]
  exact generates_of_power a hs L he (π ⁻¹ᵁ V.val) (hgen V)

end BCHM.Graphs
end
