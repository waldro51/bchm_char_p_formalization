module

public import BCHM.Divisors
public import BCHM.Session3.ParameterForms
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Differential frames at the generic point of a divisor

A uniformizer and lifts of a differential basis of the residue field
give an integral frame. Its determinant has order zero in the stalk.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Adjunction
variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    {X Y : Variety k} {d : ℕ}
attribute [local instance] Variety.scalars

theorem residueSpan (g : K ≃ₐ[k] L) (a : Fin d → K)
    (h : Submodule.span L (Set.range fun i => D k L (g (a i))) = ⊤) :
    Submodule.span K (Set.range fun i => D k K (a i)) = ⊤ := by
  let : Algebra L K := g.symm.toAlgHom.toAlgebra
  have : IsScalarTower k L K := IsScalarTower.of_algebraMap_eq fun x => (g.symm.commutes x).symm
  let V := Submodule.span K (Set.range fun i => D k K (a i))
  have hmap (x : KaehlerDifferential k L) : KaehlerDifferential.map k k L K x ∈ V := by
    have hx : x ∈ Submodule.span L (Set.range fun i => D k L (g (a i))) := by rw [h]; trivial
    induction hx using Submodule.span_induction with
    | mem _ hi =>
      obtain ⟨i,rfl⟩ := hi
      rw [KaehlerDifferential.map_D, show algebraMap L K (g (a i)) = a i from g.symm_apply_apply _]
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact V.zero_mem
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact V.add_mem h₁ h₂
    | smul c _ _ hv =>
      rw [map_smul, ← IsScalarTower.algebraMap_smul K]
      exact V.smul_mem _ hv
  apply top_unique
  rw [← span_range_derivation k K, Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  have hx := hmap (D k L (g x))
  rwa [KaehlerDifferential.map_D, show algebraMap L K (g x) = x from g.symm_apply_apply _] at hx

theorem uniformizer (x : X.S) [IsDiscreteValuationRing (X.S.presheaf.stalk x)]
    {e : X.F} (he : Scheme.ord e x = 1) :
    ∃ b : X.S.presheaf.stalk x, algebraMap (X.S.presheaf.stalk x) X.S.functionField b = e ∧
      Ideal.span {b} = IsLocalRing.maximalIdeal _ := by
  obtain ⟨b,hb⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := x) e).mpr (by omega)
  have hb0 : b ≠ 0 := by
    intro h
    simp [← hb, h] at he
  obtain ⟨w,hw⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk x)
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hw
  rw [← hb, Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow b u hw n hu] at he
  obtain rfl : n = 1 := by omega
  refine ⟨b,hb, ((IsDiscreteValuationRing.irreducible_iff_uniformizer b).mp ?_).symm⟩
  rwa [hu, pow_one, mul_comm, irreducible_mul_units]

abbrev wedge (X : Variety k) (t : Fin d → X.F) :=
  exteriorPower.ιMulti X.F d (fun i => D k X.F (t i))

theorem spanOfWedge (Y : Variety k) [PerfectField k] (s : Fin d → Y.F)
    (hd : topologicalKrullDim Y.S = d) (hs : wedge Y s ≠ 0) :
    Submodule.span Y.F (Set.range fun i => D k Y.F (s i)) = ⊤ := by
  obtain ⟨hfin, hdim⟩ := Y.differentialDimension
  have hi : LinearIndependent Y.F (fun i => D k Y.F (s i)) := by
    by_contra h
    exact hs (AlternatingMap.map_linearDependent _ _ h)
  apply hi.span_eq_top_of_card_eq_finrank'
  rw [Fintype.card_fin]
  exact_mod_cast hd.symm.trans hdim

theorem integralFrame [PerfectField k] (x : X.S)
    (b : X.S.presheaf.stalk x) (hb : Ideal.span {b} = IsLocalRing.maximalIdeal _)
    (a : Fin d → X.S.presheaf.stalk x)
    (h : letI := X.stalkScalars x
         letI : Algebra k (X.S.residueField x) :=
           ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
         Submodule.span (X.S.residueField x)
           (Set.range fun i => D k (X.S.residueField x) (X.S.residue x (a i))) = ⊤) :
    letI := X.stalkScalars x
    Submodule.span (X.S.presheaf.stalk x)
      (Set.range fun i => D k (X.S.presheaf.stalk x) (Fin.cons (α := fun _ => X.S.presheaf.stalk x) b a i)) = ⊤ := by
  let := X.stalkScalars x
  have := X.stalk_essFinite x
  let R := X.S.presheaf.stalk x
  let κ := IsLocalRing.ResidueField R
  let : Algebra k κ :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  have : IsScalarTower k R κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht : Ideal.span (Set.range fun _ : Unit => b) = IsLocalRing.maximalIdeal R := by
    simpa using hb
  have he := local_spanning_differentials (k := k) (fun _ : Unit => b) ht a h
  apply top_unique
  rw [← he]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl => exact ⟨0, by simp⟩
  | inr i => exact ⟨i.succ, by simp⟩

theorem residueEquiv (f : Y.S ⟶ X.S) (ho : f ≫ X.toSpec = Y.toSpec)
    (hf : Function.Surjective (f.stalkMap (genericPoint Y.S))) :
    let x := f (genericPoint Y.S)
    letI : Algebra k (X.S.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
    ∃ g : X.S.residueField x ≃ₐ[k] Y.F,
      ∀ a : X.S.presheaf.stalk x, g (X.S.residue x a) = f.stalkMap (genericPoint Y.S) a := by
  let y := genericPoint Y.S
  let x := f y
  let e := (Scheme.ΓSpecIso (.of k)).inv
  let : Algebra k (X.S.residueField x) := (e ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  let : Algebra k (Y.S.residueField y) := (e ≫ Y.toSpec.appTop ≫ Y.S.Γevaluation y).hom.toAlgebra
  let r : X.S.residueField x →ₐ[k] Y.S.residueField y := {
    toRingHom := (f.residueFieldMap y).hom
    commutes' := fun c => by
      change f.residueFieldMap y (X.S.Γevaluation (f y) (X.toSpec.appTop (e c))) =
        Y.S.Γevaluation y (Y.toSpec.appTop (e c))
      rw [Scheme.Γevaluation_naturality_apply, ← ho]
      rfl }
  have hres (a) : r (X.S.residue x a) = Y.S.residue y (f.stalkMap y a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap f y)) a
  have hs : Function.Surjective r := by
    intro t
    obtain ⟨u,rfl⟩ := Y.S.residue_surjective y t
    obtain ⟨v,rfl⟩ := hf u
    exact ⟨_, hres v⟩
  let g : Y.F ≃ₐ[k] Y.S.residueField y :=
    AlgEquiv.ofCommutes (genericResidueEquiv Y.S) (fun _ => rfl)
  refine ⟨(AlgEquiv.ofBijective r ⟨r.injective, hs⟩).trans g.symm, fun a => ?_⟩
  exact g.symm_apply_eq.mpr (hres a)

set_option maxHeartbeats 600000 in
theorem residueFrameOrder [PerfectField k]
    (f : Y.S ⟶ X.S) (ho : f ≫ X.toSpec = Y.toSpec)
    (hf : Function.Surjective (f.stalkMap (genericPoint Y.S)))
    (P : Prime X) (hP : f (genericPoint Y.S) = P.val) (hx : IsNormal X.S)
    (s : Fin d → Y.F) (hd : topologicalKrullDim Y.S = d) (hs : wedge Y s ≠ 0)
    (e : X.F) (he : ord P e = 1) (t : Fin d → X.F)
    (ht : ∀ i, RestrictsFunction f (t i) (s i)) :
    topologicalKrullDim X.S = ((d+1 : ℕ) : WithBot ℕ∞) ∧ wedge X (Fin.cons e t) ≠ 0 ∧
      IsLeast (frameOrders P (wedge X (Fin.cons e t))) 0 := by
  let y := genericPoint Y.S
  let x := f y
  let Q : Prime X := ⟨x, (congrArg Order.coheight hP).trans P.property⟩
  have heq : Q = P := Subtype.ext hP
  rw [← heq] at he ⊢
  have : IsDiscreteValuationRing (X.S.presheaf.stalk x) := primeStalkDVR hx Q
  obtain ⟨b,hb,hπ⟩ := uniformizer (X := X) x he
  choose a ha hb' using ht
  let : Algebra k (X.S.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  obtain ⟨g,hg⟩ := residueEquiv f ho hf
  have hspan : Submodule.span (X.S.residueField x)
      (Set.range fun i => D k (X.S.residueField x) (X.S.residue x (a i))) = ⊤ := by
    apply residueSpan g
    have hgs (i) : g (X.S.residue x (a i)) = s i := (hg _).trans (hb' i)
    simp only [hgs]
    exact spanOfWedge Y s hd hs
  have hframe := integralFrame (X := X) x b hπ a hspan
  have hdim : topologicalKrullDim X.S = ((d+1 : ℕ) : WithBot ℕ∞) := by
    have := X.locallyFiniteType
    obtain ⟨hft, hdim⟩ := Y.genericDimension
    rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec x,
      topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec x,
      ringKrullDim_stalk_eq_coheight, show Order.coheight x = 1 from Q.property,
      g.trdeg_eq, Cardinal.toENat_eq_natCast.mpr
        (Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k Y.F)).symm]
    have hn : Cardinal.toNat (Algebra.trdeg k Y.F) = d := by exact_mod_cast hdim.symm.trans hd
    rw [hn]
    norm_num
  let := X.stalkScalars x
  have : IsScalarTower k (X.S.presheaf.stalk x) X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  have he' : (fun i => algebraMap (X.S.presheaf.stalk x) X.S.functionField
      (Fin.cons (α := fun _ => X.S.presheaf.stalk x) b a i)) = Fin.cons e t := by
    funext i
    cases i using Fin.cases with
    | zero => simpa using hb
    | succ i => simpa using ha i
  have hw : wedge X (Fin.cons e t) ≠ 0 := by
    rw [← he']
    exact generator_nonzero (K := X.F) (Fin.cons b a) hframe (X.topLine (d+1) hdim)
  refine ⟨hdim,hw,?_⟩
  have h := parameter_frame_order hx x (Fin.cons b a) hframe _ hw (one_ne_zero : (1:X.F) ≠ 0)
    (by rw [one_smul, ← he']) Q (specializes_refl x)
  simpa [ord, Scheme.ord_one] using h

end BCHM.Adjunction
end
end
