module

public import BCHM.Divisors
public import BCHM.Session2.ResolutionStalk
public import Mathlib.Tactic.Linarith

/-!
# Pulling a meeting prime back to a branch

For a normal target a regular function is a unit if it has no divisorial
zeros. Apply this test upstairs to the restriction of a local equation for
a Cartier multiple of the meeting prime.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
variable {k : Type u} [Field k] {X Y : Variety k}

private theorem unitAt (hx : IsNormal X.S) (V : X.S.Opens) [Nonempty V]
    (s : Γ(X.S, V)) (hs : X.S.germToFunctionField V s ≠ 0) (x : X.S) (hxV : x ∈ V)
    (W : X.S.Opens) (hxW : x ∈ W)
    (h : ∀ P : Prime X, P.val ∈ W → ord P (X.S.germToFunctionField V s) = 0) :
    IsUnit (X.S.presheaf.germ V x hxV s) := by
  have : Nonempty W := ⟨⟨x, hxW⟩⟩
  obtain ⟨t, ht, _⟩ := regularInCodimensionOne hx W (X.S.germToFunctionField V s)⁻¹
    (fun P hP => by rw [ord, Scheme.ord_inv, show Scheme.ord _ P.val = 0 from h P hP]; simp)
  refine IsUnit.of_mul_eq_one (X.S.presheaf.germ W x hxW t) ?_
  apply IsFractionRing.injective (X.S.presheaf.stalk x) X.S.functionField
  rw [map_mul, X.S.algebraMap_germ_eq_germToFunctionField hxV,
    X.S.algebraMap_germ_eq_germToFunctionField hxW, ht, mul_inv_cancel₀ hs, map_one]

private theorem unitAtPullback (f : Y.S ⟶ X.S) (V : X.S.Opens) (s : Γ(X.S, V))
    (y : Y.S) (h : f y ∈ V) :
    IsUnit (Y.S.presheaf.germ (f ⁻¹ᵁ V) y h (f.app V s)) ↔
      IsUnit (X.S.presheaf.germ V (f y) h s) := by
  rw [← f.germ_stalkMap_apply]
  exact isUnit_map_iff (f.stalkMap y).hom _

theorem branchThrough (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (P R : Prime X) (hneq : P ≠ R) (hR : QCartier R.divisor)
    (f : Y.S ⟶ X.S) (hf : P.locus ⊆ Set.range f)
    (y : Y.S) (hxP : f y ∈ P.locus) (hxR : f y ∈ R.locus) :
    ∃ Q : Prime Y, f Q.val ∈ R.locus ∧ y ∈ Q.locus := by
  obtain ⟨m, hm, hcart⟩ := hR
  obtain ⟨V, t, hyV, ht, hord⟩ := hcart (f y)
  have : Nonempty V := ⟨⟨_, hyV⟩⟩
  have hP : P.val ∈ V := (specializes_iff_mem_closure.mpr hxP).mem_open V.isOpen hyV
  have hR' : R.val ∈ V := (specializes_iff_mem_closure.mpr hxR).mem_open V.isOpen hyV
  have hcoef (Q : Prime X) (hq : Q.val ∈ V) : ord Q t = if R = Q then (m : ℤ) else 0 := by
    have ho := hord Q hq
    by_cases he : R = Q
    · rw [ite_eq_left he]
      subst Q
      simp [Prime.divisor, nsmul_eq_mul] at ho
      exact_mod_cast ho.symm
    · rw [ite_eq_right he]
      simpa [Prime.divisor, he] using ho.symm
  obtain ⟨s, hs, _⟩ := regularInCodimensionOne hx V t (fun Q hq => by
    rw [hcoef Q hq]
    split <;> simp)
  have hunit (z : X.S) (hz : z ∈ V) (hzr : z ∉ R.locus) :
      IsUnit (X.S.presheaf.germ V z hz s) := by
    let U : X.S.Opens := ⟨R.locusᶜ, isClosed_closure.isOpen_compl⟩
    refine unitAt hx V s (by rwa [hs]) z hz (V ⊓ U) ⟨hz, hzr⟩ ?_
    intro Q hQ
    have hn : R ≠ Q := by
      rintro rfl
      exact hQ.2 (subset_closure (Set.mem_singleton _))
    rw [hs, hcoef Q hQ.1, ite_eq_right hn]
  have hpR : P.val ∉ R.locus := by
    intro hl
    have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hl)
    have hlt := lt_of_le_not_ge hle (fun hge => hneq (Subtype.ext
      ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq))
    have := Order.coheight_add_one_le hlt
    rw [P.property, R.property] at this
    norm_num at this
  obtain ⟨z, hz⟩ := hf (subset_closure (Set.mem_singleton _))
  have hzV : f z ∈ V := hz.symm ▸ hP
  have : Nonempty (f ⁻¹ᵁ V) := ⟨⟨y, hyV⟩⟩
  have hne : Y.S.germToFunctionField (f ⁻¹ᵁ V) (f.app V s) ≠ 0 := by
    have hu := (unitAtPullback f V s z hzV).mpr (hunit _ hzV (by rwa [hz]))
    rw [← Y.S.algebraMap_germ_eq_germToFunctionField (x := z) hzV]
    exact Scheme.algebraMap_functionField_ne_zero hu.ne_zero
  by_contra! hbad
  let T := {Q : Prime Y | ord Q (Y.S.germToFunctionField _ (f.app V s)) ≠ 0}
  have hfin : T.Finite := finiteOrderSupport _
  let W : Y.S.Opens := ⟨(⋃ Q ∈ T, Q.locus)ᶜ,
    (hfin.isClosed_biUnion fun _ _ => isClosed_closure).isOpen_compl⟩
  have hyW : y ∈ W := by
    intro hn
    obtain ⟨Q,hQ,hyQ⟩ := Set.mem_iUnion₂.mp hn
    have hu := (specializes_iff_mem_closure.mpr hyQ).mem_open (f ⁻¹ᵁ V).isOpen hyV
    have hne : f Q.val ∉ R.locus := fun h => hbad Q h hyQ
    apply hQ
    rw [ord, ← Y.S.algebraMap_germ_eq_germToFunctionField hu]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit
      ((unitAtPullback f V s Q.val hu).mpr (hunit _ hu hne))
  have hu : IsUnit (Y.S.presheaf.germ (f ⁻¹ᵁ V) y hyV (f.app V s)) := by
    apply unitAt hy _ _ hne _ _ W hyW
    intro Q hQ
    by_contra hn
    exact hQ (Set.mem_iUnion₂.mpr ⟨Q,hn,subset_closure rfl⟩)
  have hu' := (unitAtPullback f V s y hyV).mp hu
  have hbasic := (X.S.mem_basicOpen s (f y) hyV).mpr hu'
  have hmem := (specializes_iff_mem_closure.mpr hxR).mem_open (X.S.basicOpen s).isOpen hbasic
  have hzero := Scheme.ord_eq_zero_of_mem_basicOpen (X := X.S) ⟨R.val, hR'⟩ hmem
  change ord R (X.S.germToFunctionField V s) = 0 at hzero
  rw [hs, hcoef R hR', ite_eq_left rfl] at hzero
  omega

theorem branchMeetsPrime (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (P R : Prime X) (hneq : P ≠ R) (hR : QCartier R.divisor)
    (f : Y.S ⟶ X.S) (hf : P.locus ⊆ Set.range f)
    (hm : (P.locus ∩ R.locus).Nonempty) :
    ∃ Q : Prime Y, f Q.val ∈ R.locus := by
  obtain ⟨x, hxP, hxR⟩ := hm
  obtain ⟨y, rfl⟩ := hf hxP
  obtain ⟨Q,hQ,_⟩ := branchThrough hx hy P R hneq hR f hf y hxP hxR
  exact ⟨Q,hQ⟩

end BCHM.Adjunction
end
end
