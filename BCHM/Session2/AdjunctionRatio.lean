module

public import BCHM.Session2.AdjunctionResidue
public import BCHM.Session2.AdjunctionRestriction
import BCHM.Session2.Residues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-!
# Comparing the residues of two differentials

Compute the ratio before and after taking residues by the same determinant
over the DVR. Changing the uniformizer contributes an additional term in
the maximal ideal, which vanishes in the residue field.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Adjunction
variable {d : ℕ}

private theorem determinantRatio {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (F : M [⋀^Fin d]→ₗ[R] N) (x : M) (g : Fin d → M)
    (hs : Submodule.span R (Set.range (Fin.cons x g)) = ⊤)
    (h : ∀ (v : Fin d → M) (i : Fin d), v i = x → F v = 0)
    (w : Fin d → M) : ∃ a : R, F w = a • F g := by
  let L := exteriorPower.alternatingMapLinearEquiv F
  let S := Submodule.span R ({F g} : Set N)
  have hs' : ⊤ ≤ S.comap L := by
    rw [← exteriorPower.ιMulti_span_of_span R d _ hs, Submodule.span_le]
    rintro _ ⟨v,hv,rfl⟩
    change L (exteriorPower.ιMulti R d v) ∈ S
    rw [show L (exteriorPower.ιMulti R d v) = F v from
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti F v]
    by_cases he : ∃ i, v i = x
    · obtain ⟨i,hi⟩ := he
      rw [h v i hi]
      exact S.zero_mem
    have hm (i) : v i ∈ Set.range g := by
      obtain ⟨j,hj⟩ := (show Set.range v ⊆ Set.range (Fin.cons x g) from hv) (Set.mem_range_self i)
      cases j using Fin.cases with
      | zero => exact (he ⟨i,by simpa using hj.symm⟩).elim
      | succ j => exact ⟨j,by simpa using hj⟩
    choose t ht using hm
    rw [show v = g ∘ t from (funext ht).symm]
    by_cases hi : Function.Injective t
    · let e := Equiv.ofBijective t (Finite.injective_iff_bijective.mp hi)
      change F (g ∘ e) ∈ S
      rw [AlternatingMap.map_perm, Units.smul_def]
      rw [← Int.cast_smul_eq_zsmul R]
      exact S.smul_mem _ (Submodule.mem_span_singleton_self _)
    rw [AlternatingMap.map_eq_zero_of_not_injective F (g ∘ t) (fun hinj =>
      hi (fun _ _ heq => hinj (congrArg g heq)))]
    exact S.zero_mem
  have hw : L (exteriorPower.ιMulti R d w) ∈ S := hs' (show _ ∈ ⊤ from trivial)
  rw [show L (exteriorPower.ιMulti R d w) = F w from
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti F w] at hw
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨a,ha.symm⟩

variable {k K L R : Type u} [Field k] [Field K] [Field L] [CommRing R]
  [Algebra k K] [Algebra k L] [Algebra k R] [Algebra R K] [Algebra R L]
  [IsScalarTower k R K] [IsScalarTower k R L]

private def liftAlternating {N : Type u} [AddCommGroup N] [Module K N] [m : Module R N]
    [t : IsScalarTower R K N] (f : KaehlerDifferential k K [⋀^Fin d]→ₗ[K] N) :
    KaehlerDifferential k R [⋀^Fin d]→ₗ[R] N :=
  let g : KaehlerDifferential k K [⋀^Fin d]→ₗ[R] N :=
    { f.toMultilinearMap.restrictScalars R with
      map_eq_zero_of_eq' := f.map_eq_zero_of_eq' }
  g.compLinearMap (KaehlerDifferential.map k k R K)

private theorem derivativesCons {M N : Type u} (p : M → N) (x : M) (v : Fin d → M) :
    (fun i => p (Fin.cons (α := fun _ => M) x v i)) = Fin.cons (p x) (fun i => p (v i)) := by
  funext i
  cases i using Fin.cases <;> simp

private theorem commonRatio (b : R) (hb : algebraMap R L b = 0)
    (a : Fin d → R) (hs : Submodule.span R (Set.range fun i => D k R (Fin.cons (α := fun _ => R) b a i)) = ⊤)
    (a' : Fin d → R) :
    ∃ c : R,
      exteriorPower.ιMulti K (d+1)
        (fun i => D k K (algebraMap R K (Fin.cons (α := fun _ => R) b a' i))) =
        algebraMap R K c • exteriorPower.ιMulti K (d+1)
          (fun i => D k K (algebraMap R K (Fin.cons (α := fun _ => R) b a i))) ∧
      exteriorPower.ιMulti L d (fun i => D k L (algebraMap R L (a' i))) =
        algebraMap R L c • exteriorPower.ιMulti L d (fun i => D k L (algebraMap R L (a i))) := by
  letI mK : Module R (⋀[K]^(d+1) (KaehlerDifferential k K)) :=
    Module.compHom _ (algebraMap R K)
  letI mL : Module R (⋀[L]^d (KaehlerDifferential k L)) :=
    Module.compHom _ (algebraMap R L)
  letI tK : IsScalarTower R K (⋀[K]^(d+1) (KaehlerDifferential k K)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI tL : IsScalarTower R L (⋀[L]^d (KaehlerDifferential k L)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let A := exteriorPower.ιMulti K (d+1) (M := KaehlerDifferential k K)
  let B := exteriorPower.ιMulti L d (M := KaehlerDifferential k L)
  let G := liftAlternating (R := R) (m := mK) (t := tK) (A.curryLeft (D k K (algebraMap R K b)))
  let H := liftAlternating (R := R) (m := mL) (t := tL) B
  let F := G.prod H
  have hg (v : Fin d → KaehlerDifferential k R) : G v =
      A (Fin.cons (D k K (algebraMap R K b)) (fun i => KaehlerDifferential.map k k R K (v i))) := rfl
  have hh (v : Fin d → KaehlerDifferential k R) : H v =
      B (fun i => KaehlerDifferential.map k k R L (v i)) := rfl
  have h (v : Fin d → KaehlerDifferential k R) (i : Fin d) (hi : v i = D k R b) : F v = 0 := by
    refine Prod.ext (show G v = 0 from ?_) (show H v = 0 from ?_)
    · rw [hg]
      exact A.map_eq_zero_of_eq _ (i := 0) (j := i.succ) (by simp [hi]) (Fin.succ_ne_zero _).symm
    · rw [hh]
      exact B.map_coord_zero i (by simp [hi,hb])
  rw [derivativesCons] at hs
  obtain ⟨c,hc⟩ := determinantRatio F _ _ hs h (fun i => D k R (a' i))
  have hc₁ : G (fun i => D k R (a' i)) = c • G (fun i => D k R (a i)) :=
    congrArg Prod.fst hc
  have hc₂ : H (fun i => D k R (a' i)) = c • H (fun i => D k R (a i)) :=
    congrArg Prod.snd hc
  refine ⟨c, ?_, ?_⟩
  · rw [← IsScalarTower.algebraMap_smul K c] at hc₁
    simp only [hg, KaehlerDifferential.map_D] at hc₁
    rw [derivativesCons (fun z => D k K (algebraMap R K z)) b a',
      derivativesCons (fun z => D k K (algebraMap R K z)) b a]
    exact hc₁
  · rw [← IsScalarTower.algebraMap_smul L c] at hc₂
    simpa only [hh, KaehlerDifferential.map_D] using hc₂

variable {X Y : Variety k}
attribute [local instance] Variety.scalars

private theorem productWedge (v e : X.F) (t : Fin d → X.F) :
    wedge X (Fin.cons (v*e) t) =
      v • wedge X (Fin.cons e t) + e • wedge X (Fin.cons v t) := by
  let A := exteriorPower.ιMulti X.F (d+1) (M := KaehlerDifferential k X.F)
  let x := fun i => D k X.F (t i)
  have hw (w : X.F) : wedge X (Fin.cons w t) = A.curryLeft (D k X.F w) x := by
    unfold wedge
    rw [derivativesCons]
    rfl
  rw [hw, hw, hw, Derivation.leibniz, map_add, map_smul, map_smul]
  rfl

set_option maxHeartbeats 900000 in
theorem changeRatio [PerfectField k] (f : Y.S ⟶ X.S) (ho : f ≫ X.toSpec = Y.toSpec)
    (hf : Function.Surjective (f.stalkMap (genericPoint Y.S)))
    (P : Prime X) (hP : f (genericPoint Y.S) = P.val) (hx : IsNormal X.S)
    (s : Fin d → Y.F) (hd : topologicalKrullDim Y.S = d) (hs : wedge Y s ≠ 0)
    (e : X.F) (he : ord P e = 1) (t : Fin d → X.F)
    (ht : ∀ i, RestrictsFunction f (t i) (s i))
    (s' : Fin d → Y.F) (e' : X.F) (he' : ord P e' = 1) (t' : Fin d → X.F)
    (ht' : ∀ i, RestrictsFunction f (t' i) (s' i)) :
    ∃ (r : X.F) (y : Y.F), RestrictsFunction f r y ∧
      wedge X (Fin.cons e' t') = (r*(e'/e)) • wedge X (Fin.cons e t) ∧
      wedge Y s' = y • wedge Y s := by
  have he0 : e ≠ 0 := by intro h; simp [ord, h] at he
  have he0' : e' ≠ 0 := by intro h; simp [ord, h] at he'
  have hre := (Comparison.restrictZeroAt hx f hP he0).mpr he.ge
  obtain ⟨z, hz, hz0⟩ := restrictionOfOrder hx hP (div_ne_zero he0' he0) (by
    unfold ord at *
    rw [Scheme.ord_div _ he0' he0, he, he', sub_self])
  let η := genericPoint Y.S
  let x := f η
  let R := X.S.presheaf.stalk x
  let ι := algebraMap R X.S.functionField
  let φ := (f.stalkMap η).hom
  let Q : Prime X := ⟨x, (congrArg Order.coheight hP).trans P.property⟩
  have heq : Q = P := Subtype.ext hP
  rw [← heq] at he
  have : IsDiscreteValuationRing R := primeStalkDVR hx Q
  obtain ⟨b,hb,hπ⟩ := uniformizer (X := X) x he
  have hb0 : φ b = 0 := Session1.restrict_unique ⟨b,hb,rfl⟩ hre
  choose a ha ha' using ht
  choose u hu hu' using ht'
  let : Algebra k (X.S.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  obtain ⟨g,hg⟩ := residueEquiv f ho hf
  have hspan : Submodule.span (X.S.residueField x)
      (Set.range fun i => D k (X.S.residueField x) (X.S.residue x (a i))) = ⊤ := by
    apply residueSpan g
    have hgs (i) : g (X.S.residue x (a i)) = s i := (hg _).trans (ha' i)
    simp only [hgs]
    exact spanOfWedge Y s hd hs
  have hframe := integralFrame (X := X) x b hπ a hspan
  have hlift (b : R) (a : Fin d → R) :
      (fun i => ι (Fin.cons (α := fun _ => R) b a i)) = Fin.cons (ι b) (fun i => ι (a i)) :=
    derivativesCons _ b a
  let := X.stalkScalars x
  let : Algebra R Y.F := φ.toAlgebra
  have : IsScalarTower k R X.S.functionField := IsScalarTower.of_algebraMap_eq fun _ =>
    (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  have : IsScalarTower k R Y.F := IsScalarTower.of_algebraMap_eq fun c =>
    (g.commutes c).symm.trans (hg (algebraMap k R c))
  obtain ⟨c,hc,hc'⟩ := commonRatio (K := X.F) (L := Y.F) b hb0 a hframe u
  change wedge X (fun i => ι (Fin.cons (α := fun _ => R) b u i)) = ι c •
    wedge X (fun i => ι (Fin.cons (α := fun _ => R) b a i)) at hc
  rw [hlift, hlift, show ι b = e from hb, funext ha, funext hu] at hc
  change wedge Y (fun i => φ (u i)) = φ c • wedge Y (fun i => φ (a i)) at hc'
  rw [funext ha', funext hu'] at hc'
  obtain ⟨v,hv,hvz⟩ := hz
  obtain ⟨q,hq⟩ := stalk_frame_unit x (Fin.cons b a) hframe Q (specializes_refl x) (Fin.cons v u)
  change wedge X (fun i => ι (Fin.cons (α := fun _ => R) v u i)) = ι q •
    wedge X (fun i => ι (Fin.cons (α := fun _ => R) b a i)) at hq
  rw [hlift, hlift, show ι b = e from hb, show ι v = e'/e from hv, funext ha, funext hu] at hq
  have hz' : RestrictsFunction f (e'/e) z := ⟨v,hv,hvz⟩
  refine ⟨ι c + e * ι q * (e'/e)⁻¹, φ c, ?_, ?_, hc'⟩
  · have hq' : RestrictsFunction f (ι q) (φ q) := ⟨q,rfl,rfl⟩
    have h1 : RestrictsFunction f (ι c) (φ c) := ⟨c,rfl,rfl⟩
    simpa only [zero_mul, add_zero] using Comparison.restrictAdd h1
      (Session1.restrict_mul (Session1.restrict_mul hre hq') (Session1.restrict_inv hz' hz0))
  · have hn := div_ne_zero he0' he0
    have hprod := productWedge (X := X) (e'/e) e t'
    rw [div_mul_cancel₀ _ he0, hc, hq, smul_smul, smul_smul, ← add_smul] at hprod
    rw [hprod]
    congr 1
    rw [add_mul, mul_assoc (e * ι q), inv_mul_cancel₀ hn, mul_one, mul_comm (ι c)]

end BCHM.Adjunction
end
end
