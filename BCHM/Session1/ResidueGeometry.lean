module

public import BCHM.Session1.ResidueStratification
public import BCHM.Session1.ResidueStalk
public import BCHM.Session1.ResidueGather
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.SpecializationLifting
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.SpecializationFiniteTypeLocallyConstantModule

/-! A constructible integral module sheaf admits finitely many stalk
tests. Choose the geometric points of the generic points of each
stratum, and lift specializations to their strict henselizations. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits GrothendieckTopology AlgebraicGeometry
universe u
namespace BCHM.Session1.Lattice

attribute [local instance] right_int weak_int

variable (B : BigEtaleSite.{u})

theorem on_stratum (T : B.Scheme) (E : ℕ → IntEt B T)
    (hE : ∀ q, q ≤ 2 → constant_type B T (E q))
    (x y : T.obj) (hyx : y ⤳ x) :
    ∃ e : Gp B T y ⟶ Gp B T x, ∀ q, q ≤ 2 → IsIso (e.sheafFiber.app (E q)) := by
  let s := GeometricPoint.ofPoint T.obj x
  let t := GeometricPoint.ofPoint T.obj y
  obtain ⟨v,hv,_⟩ := exists_lift_toStrictHenselization_of_specializes B T.obj T.property
    y x hyx t s (GeometricPoint.ofPoint_liesOver ..) (GeometricPoint.ofPoint_liesOver ..)
  let σ : GeometricSpecialization B T.obj T.property s := ⟨t,v,hv⟩
  let a : (Gp B T x).fiber ⟶ (Gp B T y).fiber := specializationFiberHom σ
  refine ⟨⟨a⟩,fun q hq => ?_⟩
  rw [stalk_pre (B := B) (X := T) (x := x) (y := y) a]
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (bijective_specializationMapOnStalks_of_isFiniteTypeLocallyConstantModuleSheaf B
      T.obj T.property ℤ (E q) (hE q hq) s σ)

theorem flat_base {S T : B.Scheme} (f : T ⟶ S) :
    RepresentablyFlat (smallEtaleBaseChange B f) := by
  let g := smallEtaleBaseChange B f
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) g :=
    Functor.preservesLimitsOfShape_pempty_of_isTerminal g
      (SmallEtale.finalIsTerminal B S.obj S.property)
      ((SmallEtale.finalIsTerminal B S.obj S.property).isTerminalObj g)
  have : HasFiniteLimits (SmallEtale B S.obj S.property) :=
    hasFiniteLimits_of_hasTerminal_and_pullbacks
  have : PreservesFiniteLimits g := preservesFiniteLimits_of_preservesTerminal_and_pullbacks g
  exact flat_of_preservesFiniteLimits g

theorem finite_samples (S : B.Scheme) [IsNoetherian S.obj]
    (E : ℕ → IntEt B S) (G : ℕ → Sheaf (Top B S) AddCommGrpCat.{u+1})
    [HasSheafify (Top B S) AddCommGrpCat.{u+1}]
    (a : ∀ q, (G q).obj ≅ (E q).obj ⋙ forgetInt)
    {ℓ : ℕ} (hl : 0 < ℓ) (hk : ℓ • 𝟙 (G 2) = 0)
    (h : ∀ q, q ≤ 2 → IsConstructibleModuleSheaf B S ℤ (E q)) :
    ∃ (I : Type u) (P : I → Point.{u} (Top B S)) (Z : Set I), Z.Finite ∧
      (∀ y : S.obj, ∃ x, ∀ V, (P x).fiber.obj V →
        y ∈ Set.range ((SmallEtale.toEtaleSite B S.obj S.property).obj V).hom) ∧
      (∀ y ∈ Z, Finite (((P y).sheafFiber (A := AddCommGrpCat.{u+1})).obj (G 2))) ∧
      (∀ x, ∃ y ∈ Z, ∃ e : P y ⟶ P x, ∀ q, q ≤ 2 →
        Function.Bijective (e.sheafFiber.app (G q))) := by
  have hn := (AlgebraicGeometry.isNoetherian_iff S.obj).mp inferInstance
  have : CompactSpace S.obj := hn.2
  have : IsLocallyNoetherian S.obj := hn.1
  have : QuasiSeparatedSpace S.obj := IsLocallyNoetherian.quasiSeparatedSpace
  obtain ⟨r,hr⟩ := common_strata B S E h
  refine gather_tests E G a hl hk r.piece r.inclusion ?_ (fun i => ?_)
  · intro y
    exact Set.mem_iUnion.mp (show y ∈ ⋃ i, Set.range (B.inclusion.map (r.inclusion i)).base
      from by rw [← r.covers]; trivial)
  · let T := r.piece i
    let f := r.inclusion i
    let g := smallEtaleBaseChange B f
    let L (q : ℕ) := (stratum_functor B f).obj (E q)
    have : IsImmersion (B.inclusion.map f) := r.isImmersion i
    have : TopologicalSpace.NoetherianSpace (B.inclusion.obj S) :=
      inferInstanceAs (TopologicalSpace.NoetherianSpace S.obj)
    have : TopologicalSpace.NoetherianSpace T.obj :=
      (B.inclusion.map f).isEmbedding.isInducing.noetherianSpace
    have : RepresentablyFlat g := flat_base B f
    refine stratum_tests B f g (fun x => geometricPointFiberBaseChangeIso B f
      (GeometricPoint.ofPoint T.obj x)) E ?_ (on_stratum B T L (hr i))
    intro x
    have ht := isFG_etaleStalk_of_isFiniteTypeLocallyConstantModuleSheaf B T.obj T.property
      ℤ (L 2) (hr i 2 le_rfl) (GeometricPoint.ofPoint T.obj x)
    rw [ModuleCat.isFG_iff] at ht
    exact ht

end BCHM.Session1.Lattice
end