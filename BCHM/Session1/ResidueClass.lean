module

public import BCHM.Session1.ResidueApplication
public import BCHM.Session1.ResidueCurve
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.MultiplicativeFirstCohomologyNaturality
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.Sequence

/-! The relative Picard tests furnished by a finite family of base
points detecting the first coefficient sheaf in degrees zero to two. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.EtaleCohomology Stacks.Kummer Stacks.Picard
attribute [local instance high] AlgebraicGeometry.Scheme.hasSheafify_smallEtaleTopology
universe u
namespace BCHM.Session1.Lattice

local instance extEt (Y : Scheme.{u}) : HasExt.{u+2} (AbEt Y) := HasExt.standard _

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
    (hπ : ProjectiveOver π) (hx : IsNormal X.S)

theorem coefficients_unit (Y : Variety k) {ℓ : ℕ} (hu : (ℓ : k) ≠ 0) (n : ℕ) :
    IsUnit ((ℓ^n : ℕ) : Γ(Y.S,⊤)) := by
  let g : k →+* Γ(Y.S,⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ Y.toSpec.appTop).hom
  simpa only [map_natCast,Nat.cast_pow,map_pow] using (isUnit_iff_ne_zero.mpr hu).pow n |>.map g

abbrev μ (Y : Scheme.{u}) (ℓ : ℕ) (n : ℕ) := rootsOfUnitySheaf.{u,0} Y (ℓ^n)

variable [IsAlgClosed k] {D : Type (u+1)} [Category.{u} D] (J : GrothendieckTopology D)
    [HasSheafify J AddCommGrpCat.{u+1}] (ρ : D ⥤ U.S.Etale)
    [(ρ ⋙ smallEtaleBaseChange π).IsContinuous J X.S.smallEtaleTopology]
    [EnoughInjectives (AbEt X.S)]
    [(imageFunctor π J ρ).Additive] [PreservesFiniteLimits (imageFunctor π J ρ)]
    {I : Type*} (P : I → GrothendieckTopology.Point.{u} J)

include hπ hx in
theorem rank_of_samples {T : D} (hT : IsTerminal T) {ℓ : ℕ} (hℓ : 1 < ℓ) (hu : (ℓ : k) ≠ 0)
    (hc : ∀ y : U.S, IsClosed ({y} : Set U.S) →
      ∃ x, ∀ V : D, (P x).fiber.obj V → y ∈ Set.range (ρ.obj V).hom)
    {Z : Set I} (hZ : Z.Finite)
    (hf : ∀ y ∈ Z, Finite ((atPoint J (P y)).obj
      (((imageFunctor π J ρ).rightDerived 2).obj (μ X.S ℓ 1))))
    (hz : ∀ x, ∃ y ∈ Z, ∃ e : P y ⟶ P x, ∀ q, q ≤ 2 →
      Function.Bijective (e.sheafFiber.app (((imageFunctor π J ρ).rightDerived q).obj
        (μ X.S ℓ 1)))) :
    ∃ d, ∀ b : Fin d → {D : Divisor X // Cartier D}, ¬ LinearIndependent ℝ
      (fun i (C : {C : Curve X // C.Vertical π}) => degree C.val (b i).val) := by
  let Q := imageFunctor π J ρ
  let G := multiplicativeSheaf.{u,0} X.S
  let A := μ X.S ℓ
  let j : ∀ n, A n ⟶ G := fun n => rootsOfUnityι.{u,0} X.S (ℓ^n)
  have w : ∀ n, j n ≫ (ℓ^n • 𝟙 G) = 0 := fun n => rootsOfUnityι_comp_powMap.{u,0} X.S _
  have h : ∀ n, (ShortComplex.mk (j n) _ (w n)).ShortExact :=
    fun n => kummerSequence_shortExact.{u,0} X.S
      (pow_ne_zero n (Nat.ne_of_gt (Nat.zero_lt_of_lt hℓ))) (coefficients_unit X hu n)
  obtain ⟨c,ht⟩ := local_equations hπ J ρ P G ℓ A j w hT h hc hz
  obtain ⟨a⟩ := derived_sequence Q G ℓ A j w h
  let Y (s : Z) := atPoint J (P s.val)
  have : AB5OfSize.{u,u} AddCommGrpCat.{u+1} := AB5OfSize_of_univLE.{u,u,u+1,u+1} _
  have : ∀ s, PreservesFiniteLimits (Y s) := fun _ => by unfold Y atPoint; infer_instance
  have : ∀ s, PreservesFiniteColimits (Y s) := fun _ => by unfold Y atPoint; infer_instance
  have : ∀ s, (Y s).Additive := fun _ => CategoryTheory.Functor.additive_of_preserves_binary_products _
  let R (s : Z) (n q : ℕ) := ((Y s).obj ((Q.rightDerived q).obj (A n)) : Type (u+1))
  have : ∀ s, Finite (R s 1 2) := fun s => hf s.val s.property
  have : Finite Z := hZ.to_subtype
  let e := etaleH1MultiplicativeAddEquivPicard.{u+2,0,u} X.S
  refine rank_of_picard_tests (S := Z) π hx hℓ R (fun s => a.fibre (Y s))
    (fun n L => c n (e.symm L)) ?_
  intro n hn L M he C hv
  obtain ⟨W,r,z,v,t,hz',hvt⟩ := ht n hn _ _ he C hv
  have hmul : ∃ w : Sheaf.H.{u+2} ((etaleAbelianInverseImage.{u,0} C.f).obj G) 1,
      etaleCohomologyRestrictionMap.{u,0,u+2} C.f G 1 (e.symm L - e.symm M) = ℓ^n • w := by
    rw [← hz']
    exact etale_multiple C.f (presentation_exact G) r (ℓ^n) z v t hvt
  obtain ⟨u,hu'⟩ := hmul
  let φ := Sheaf.H.map (multiplicativeInverseImageComparison.{u,0} C.f) 1
  let d := etaleH1MultiplicativeAddEquivPicard.{u+2,0,u} C.T.S
  refine ⟨d (φ u),sub_eq_iff_eq_add'.mp ?_⟩
  have hp := congrArg (fun x => d (φ x)) hu'
  have he' := etaleH1MultiplicativeAddEquivPicard_naturality.{u+2,0,u} C.f (e.symm L - e.symm M)
  have hmain := he'.symm.trans hp
  change schemePullbackClassHom C.f (e (e.symm L - e.symm M)) = d (φ (ℓ^n • u)) at hmain
  rw [map_sub,e.apply_symm_apply,e.apply_symm_apply,map_sub,map_nsmul,map_nsmul] at hmain
  exact hmain

end BCHM.Session1.Lattice
end
