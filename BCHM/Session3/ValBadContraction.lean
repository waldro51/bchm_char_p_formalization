module

public import BCHM.Session3.ValBadPrime
public import BCHM.Session3.GenericTypes
import BCHM.Session3.CharacterLocalization
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-! # Contraction of new marked primes to the old centre

If a principal localization carries a new bad prime, its contraction is
again bad. When the old marked point is closed over the generic point,
it suffices that the new marking kills its ideal. This allows changes
of character between successive affine models. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3.Descent
variable {k : Type u} [Field k] {T U : Variety k} {Ω Ω' : Type u} [Field Ω] [Field Ω']
  {A : Subring T.F} {C D : Set T.F} {χ : T.F → Ω} {ψ : T.F → Ω'}

private theorem finite_invert {R : Subring T.F} (h : FiniteType T R)
    {s : T.F} (hs : s ∈ R) (hz : s ≠ 0) : FiniteType T (Invert R s) := by
  obtain ⟨E,hE⟩ := h
  let F := insert s⁻¹ E
  let B := Subring.closure (Set.range (scalar T) ∪ (F : Set T.F))
  let L := invert R s hs
  have hR : R ≤ B := by
    rw [SetLike.coe_injective hE]
    exact Subring.closure_mono (Set.union_subset_union Set.Subset.rfl
      (fun _ he => Finset.mem_insert_of_mem he))
  have hi : s⁻¹ ∈ B := Subring.subset_closure (.inr (Finset.mem_insert_self ..))
  have hl : R ≤ L := fun x hx => ⟨0,by simpa using hx⟩
  refine ⟨F,Set.Subset.antisymm ?_ (show B ≤ L from Subring.closure_le.mpr ?_)⟩
  · rintro x ⟨m,hm⟩
    have hx := B.mul_mem (B.pow_mem hi m) (hR hm)
    rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hz)] at hx
  rintro x (hx|hx)
  · apply hl
    change x ∈ (R : Set T.F)
    rw [hE]
    exact Subring.subset_closure (.inl hx)
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact ⟨1,by rw [pow_one,mul_inv_cancel₀ hz];exact R.one_mem⟩
  apply hl
  change x ∈ (R : Set T.F)
  rw [hE]
  exact Subring.subset_closure (.inr hx)

theorem Bad.contract (h : Bad A D ψ) (old : Bad A C χ)
    {s : T.F} (hs : s ∈ C) (hz : s ≠ 0) (he : D = Invert C s) : Bad A C ψ := by
  have hc : C ⊆ D := by
    rw [he]
    exact fun _ hx => ⟨0,by simpa using hx⟩
  refine ⟨old.ring,old.base,h.zero,h.one,fun x hx y hy => h.add _ (hc hx) _ (hc hy),
    fun x hx y hy => h.mul _ (hc hx) _ (hc hy),h.avoid,?_⟩
  intro t ht hne hfg
  apply h.bad t (hc ht) hne
  rw [he,show Invert (Invert C s) t = Invert (Invert C t) s from by
    ext x
    constructor
    · rintro ⟨n,m,hm⟩
      exact ⟨m,n,by rwa [mul_left_comm]⟩
    · rintro ⟨m,n,hm⟩
      exact ⟨n,m,by rwa [mul_left_comm]⟩]
  obtain ⟨R,rfl⟩ := old.ring
  exact finite_invert (R := invert R t ht) hfg ⟨0,by simpa using hs⟩ hz

variable {Z Y : Chart T}

theorem Mark.mem_iff (h : Mark Z.base χ Z.x) {f : T.F} (hf : f ∈ Z.A) :
    f ∈ Z.m ↔ χ f = 0 :=
  ⟨fun he => (h.vanish f hf).mpr he.2,fun he => ⟨hf,(h.vanish f hf).mp he⟩⟩

/-- The centre is closed on the generic fibre. Its residue extension
is therefore algebraic, and positivity on its ideal suffices to
transfer each polynomial relation to any centred valuation. -/
theorem Mark.algebraic (hx : Mark Z.base χ Z.x) (h : Bad A Z.C χ)
    (g : Z.W.S ⟶ U.S) [IsAffine U.S] [LocallyOfFiniteType g] (hg : DenseRange g)
    (hA : (A : Set T.F) = Set.range fun t : Γ(U.S,⊤) =>
      Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤ (g.appTop t))))
    (hcl : ∀ y ∈ closure ({Z.x} : Set Z.W.S), g y = genericPoint U.S → y = Z.x)
    (v : T.F → ℝ) (hv : Z.AtPoint v) (f : T.F) (hf : f ∈ Z.A) :
    AlgebraicResidue A v f := by
  have hw : IsNormal Z.W.S := Z.data.2.2.2.2.2.2.1.2.1
  let e := Z.a.pull.trans Z.ι.symm
  let β := e.toRingHom.comp (algebraMap Γ(Z.W.S,⊤) Z.W.S.functionField)
  let j := (β.comp g.appTop.hom).codRestrict A fun t => by
    change _ ∈ (A : Set T.F)
    rw [hA]
    exact ⟨t,rfl⟩
  have hgen := hx.generic h g hg hA
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro t ht
    have he : e (Z.W.S.germToFunctionField ⊤ (g.appTop t)) = 0 := congrArg Subtype.val ht
    rw [map_eq_zero_iff _ e.injective,
      map_eq_zero_iff _ (Z.W.S.germToFunctionField_injective ⊤)] at he
    have hev : U.S.Γevaluation (g Z.x) t = 0 := by
      apply (map_eq_zero_iff _ (g.residueFieldMap Z.x).hom.injective).mp
      rw [Scheme.Γevaluation_naturality_apply,he,map_zero]
    rw [hgen] at hev
    have := functionField_isFractionRing_of_isAffineOpen U.S ⊤ (isAffineOpen_top U.S)
    exact (map_eq_zero_iff _ (IsFractionRing.injective Γ(U.S,⊤) U.F)).mp
      ((map_eq_zero_iff (genericResidueEquiv U.S) (genericResidueEquiv U.S).injective).mp hev)
  obtain ⟨t,ht,_⟩ := regularInCodimensionOne hw ⊤ (e.symm f) (by
    intro Q hq
    change IsSection (0 : Divisor Z.W) ⊤ 1 (e.symm f) at hf
    rcases hf with hf|hf
    · simp [hf,ord]
    · simpa using hf Q hq)
  have hβ : β t = f := e.toEquiv.eq_symm_apply.mp ht
  rw [← hβ]
  refine AlgebraicResidue.of_sections g Z.x hgen hcl A v j hj β (fun _ => rfl) ?_ t
  intro s hs
  by_cases he : β s = 0
  · exact .inl he
  refine .inr (hv.2 _ ⟨?_,?_⟩ he)
  · change IsSection (0 : Divisor Z.W) ⊤ 1 (e.symm (β s))
    rw [show e.symm (β s) = Z.W.S.germToFunctionField ⊤ s from e.symm_apply_apply _]
    right
    intro P _
    simp only [Finsupp.zero_apply,mul_zero,Int.floor_zero,add_zero]
    exact Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨P.val,trivial⟩
      (fun h => he (by rw [h,map_zero]))
  · refine ⟨Z.W.S.presheaf.germ ⊤ Z.x trivial s,(IsLocalRing.residue_eq_zero_iff _).mp hs,?_⟩
    exact (Z.W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top Z.x) s).trans
      (e.symm_apply_apply _).symm

theorem Mark.preserves (h : Mark Z.base χ Z.x) (h' : Mark Y.base ψ Y.x) (ha : Z.A ⊆ Y.A)
    (he : ∀ f ∈ Z.A, χ f = 0 ↔ ψ f = 0) : Z.m = Z.A ∩ Y.m := by
  ext f
  constructor
  · intro hf
    exact ⟨hf.1,(h'.mem_iff (ha hf.1)).mpr ((he f hf.1).mp ((h.mem_iff hf.1).mp hf))⟩
  · rintro ⟨hf,hm⟩
    exact (h.mem_iff hf).mpr ((he f hf).mpr ((h'.mem_iff (ha hf)).mp hm))

theorem marked_contraction [IsAffine U.S] (g : Z.W.S ⟶ U.S) (hg : DenseRange g)
    (hA : (A : Set T.F) = Set.range fun t : Γ(U.S,⊤) =>
      Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤ (g.appTop t))))
    (hcl : ∀ y ∈ closure ({Z.x} : Set Z.W.S), g y = genericPoint U.S → y = Z.x)
    (old : Bad A Z.C χ) (hx : Mark Z.base χ Z.x)
    (h : Bad A Y.C ψ) (hy : Mark Y.base ψ Y.x)
    {s : T.F} (hs : s ∈ Z.C) (hz : s ≠ 0) (he : Y.C = Invert Z.C s)
    (ha : Z.A ⊆ Y.A) (hm : Z.m ⊆ Y.m) :
    Bad A Z.C ψ ∧ Mark Z.base ψ Z.x ∧ Z.m = Z.A ∩ Y.m := by
  have h' := h.contract old hs hz he
  obtain ⟨z,hz⟩ := Bad.point Z.base h'
  have := Z.affine
  have hspec : Z.x ⤳ z := by
    rw [specializes_iff_forall_open]
    intro V hv hvz
    obtain ⟨t,ht,hzt⟩ := (isAffineOpen_top Z.W.S).exists_basicOpen_le
      (V := ⟨V,hv⟩) ⟨z,hvz⟩ trivial
    apply ht
    by_contra hxt
    let f := Z.ι.symm (Z.a.pull (Z.W.S.germToFunctionField ⊤ t))
    have hf : f ∈ Z.A := by
      change IsSection (0 : Divisor Z.W) ⊤ 1 (Z.a.pull.symm (Z.ι f))
      rw [show Z.a.pull.symm (Z.ι f) = Z.W.S.germToFunctionField ⊤ t by simp [f]]
      by_cases ht : t = 0
      · exact .inl (by simp [ht])
      right
      intro P _
      simp only [Finsupp.zero_apply,mul_zero,Int.floor_zero,add_zero]
      exact Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨P.val,trivial⟩ ht
    have hp := (hx.mem_iff hf).mpr ((hx.basic t).mpr hxt)
    exact (hz.basic t).mp ((hy.mem_iff (ha hf)).mp (hm hp)) hzt
  have heq : z = Z.x := hcl z hspec.mem_closure (hz.generic h' g hg hA)
  have hnew : Mark Z.base ψ Z.x := heq ▸ hz
  exact ⟨h',hnew,hnew.preserves hy ha (fun _ _ => Iff.rfl)⟩

end BCHM.Graphs.Generic
end
