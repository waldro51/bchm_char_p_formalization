module

public import BCHM.Types.Directed
import BCHM.Session1.Restriction
import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Divisors.PuncturedSpectrumAffineCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A small contraction is an isomorphism wherever the other side of the wall is. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Directed
open Session1
variable {k : Type u} [Field k] {X W Z U : Variety k}

private theorem complementPrime (U : W.S.Opens) (hU : IsAffineOpen U)
    (hn : (U : Set W.S).Nonempty) (z : W.S) (hz : z ∉ U) :
    ∃ E : Prime W, E.val ∉ U ∧ E.val ⤳ z := by
  have := W.quasiProjective.isSeparated
  have : IsAffineHom U.ι := by
    refine isAffineHom_of_forall_exists_isAffineOpen U.ι fun x => ?_
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    refine ⟨V, hxV, hV, U.ι.isAffineOpen_iff_of_isOpenImmersion.mp ?_⟩
    rw [U.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact (isAffineHom_diagonal_iff (f := W.toSpec)).mp inferInstance ⊤
      (isAffineOpen_top _) U (by simp) V (by simp) hU hV
  let B := (U : Set W.S)ᶜ
  have : QuasiSober B := U.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal.quasiSober
  let w : B := ⟨z, hz⟩
  let C : irreducibleComponents B :=
    ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
  let t : B := (genericPoints.ofComponent C).val
  have ht : t ⤳ w := (genericPoints.isGenericPoint_ofComponent C).specializes
    mem_irreducibleComponent
  have hco : Order.coheight t.val = 1 := by
    have hd := Stacks.Divisors.ringKrullDim_stalk_at_genericPoint_compl_affineOpenImmersion_eq_one
      W.S U C.property (genericPoints.isGenericPoint_ofComponent C) (.inl (U.isOpen.dense hn))
    rw [ringKrullDim_stalk_eq_coheight] at hd
    exact_mod_cast hd
  exact ⟨⟨t.val, hco⟩, t.property, ht.map continuous_subtypeVal⟩

private theorem local_equation (a : Modification X Z) (hx : IsNormal X.S) (hz : IsNormal Z.S)
    (hf : QFactorial X) (z : Z.S) (hi : IsoAt a.f z) (P : Prime Z) :
    ∃ (V : Z.S.Opens) (t : Z.F) (m : ℕ), z ∈ V ∧ 0 < m ∧ t ≠ 0 ∧
      ∀ Q : Prime Z, Q.val ∈ V → ord Q t = if P = Q then (m : ℤ) else 0 := by
  obtain ⟨A, ha, hu⟩ := hi
  obtain ⟨x,hx'⟩ := Resolution.surjective a z
  obtain ⟨E,hE,he⟩ := a.primeOver hz P
  have hq : QCartier E.divisor := by
    apply hf
    intro Q
    by_cases e : E = Q
    · exact ⟨1, by simp [Prime.divisor, e]⟩
    · exact ⟨0, by simp [Prime.divisor, e]⟩
  obtain ⟨m,hm,hM⟩ := hq
  obtain ⟨O,f,hO,hf,ho⟩ := hM x
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  let V : Z.S.Opens := ⟨(a.f '' (O : Set X.S)ᶜ)ᶜ,(a.f.isClosedMap _ O.isOpen.isClosed_compl).isOpen_compl⟩
  have hv : z ∈ V := by
    rintro ⟨y,hy,he⟩
    let x' : a.f ⁻¹ᵁ A := ⟨x,show a.f x ∈ A from hx'.symm ▸ ha⟩
    let y' : a.f ⁻¹ᵁ A := ⟨y,show a.f y ∈ A from he.symm ▸ ha⟩
    have hxy : (a.f ∣_ A) x' = (a.f ∣_ A) y' := by
      apply Subtype.ext
      exact (morphismRestrict_base_coe a.f A x').trans
        ((hx'.trans he.symm).trans (morphismRestrict_base_coe a.f A y').symm)
    have : x = y := congrArg Subtype.val ((a.f ∣_ A).homeomorph.injective hxy)
    exact hy (this ▸ hO)
  refine ⟨V,a.pull.symm f,m,hv,hm,(map_ne_zero _).mpr hf,fun Q hQ => ?_⟩
  obtain ⟨F,hF⟩ := (a.primeOver hz Q).exists
  have hFO : F.val ∈ O := by
    by_contra hn
    exact hQ ⟨_,hn,hF⟩
  rw [← a.ord_pull hz hx F Q hF, a.pull.apply_symm_apply]
  apply Int.cast_injective (α := ℝ)
  rw [← ho _ hFO]
  by_cases e : P = Q
  · subst Q
    rw [he F hF]
    simp [Prime.divisor,Finsupp.smul_apply,nsmul_eq_mul]
  have hne : E ≠ F := fun h => e (Subtype.ext (hE.symm.trans (h ▸ hF)))
  simp [e,hne,Prime.divisor,Finsupp.smul_apply]

private theorem lift_through (a : Modification X Z) (hx : IsNormal X.S) (hz : IsNormal Z.S)
    (hf : QFactorial X) (g : Modification W Z) (hw : IsNormal W.S) (hg : Small g)
    (y : W.S) (hi : IsoAt a.f (g.f y)) (E : Prime W) (he : g.f E.val ⤳ g.f y) :
    E.val ⤳ y := by
  let P : Prime Z := ⟨_,hg E⟩
  obtain ⟨V,t,m,hv,hm,ht,h⟩ := local_equation a hx hz hf (g.f y) hi P
  have hc : P.val ∈ V := he.mem_open V.isOpen hv
  obtain ⟨u,hu⟩ := germ_of_order_nonneg hz hv t (fun Q hQ => by rw [h Q hQ]; split <;> simp)
  by_contra hn
  let O : W.S.Opens := g.f ⁻¹ᵁ V ⊓ ⟨E.locusᶜ,isClosed_closure.isOpen_compl⟩
  have ho : y ∈ O := ⟨hv,mt specializes_iff_mem_closure.mpr hn⟩
  have hu' (F : Prime W) (hF : F.val ∈ O) : ord F (g.pull t) = 0 := by
    let Q : Prime Z := ⟨_,hg F⟩
    have hne : P ≠ Q := by
      intro e
      have hef : F = E := (g.primeOver hz P).unique (congrArg Subtype.val e.symm) rfl
      exact hF.2 (hef.symm ▸ (show E.val ∈ E.locus from subset_closure (Set.mem_singleton _)))
    rw [g.ord_pull hz hw F Q rfl, h Q hF.1, ite_eq_right hne]
  obtain ⟨v,hv',hv''⟩ := germ_unit_of_order_zero hw ho (g.pull t) ((map_ne_zero _).mpr ht) hu'
  have heq : g.f.stalkMap y u = v := by
    apply FaithfulSMul.algebraMap_injective _ W.S.functionField
    rw [g.pull_stalk y u,hu,hv'']
  have hunit : IsUnit u := (isUnit_map_iff (g.f.stalkMap y).hom u).mp (heq.symm ▸ hv')
  obtain ⟨A,hA,w,hw⟩ := Z.S.presheaf.exists_germ_eq u
  have : Nonempty A := ⟨⟨g.f y,hA⟩⟩
  have hw' : Z.S.germToFunctionField A w = t := by
    rw [← Z.S.algebraMap_germ_eq_germToFunctionField hA,hw,hu]
  have hB : P.val ∈ Z.S.basicOpen w :=
    he.mem_open (Z.S.basicOpen w).isOpen ((Z.S.mem_basicOpen _ _ hA).mpr (hw.symm ▸ hunit))
  obtain ⟨hPA,hPat⟩ := (Z.S.mem_basicOpen'' w P.val).mp hB
  have h0 := Scheme.ord_algebraMap_eq_zero_of_isUnit hPat
  rw [Z.S.algebraMap_germ_eq_germToFunctionField hPA,hw'] at h0
  change ord P t = 0 at h0
  rw [h P hc,ite_eq_left rfl] at h0
  exact hm.ne' (by exact_mod_cast h0)

theorem iso_other {s t : Stage U} {v : ℝ} (w : Wall s t v) (z : w.Z.S)
    (hi : IsoAt w.f.f z) : IsoAt w.g.f z := by
  have := w.Z.compact
  have : AlgebraicGeometry.IsNoetherian w.Z.S := ⟨⟩
  have := isProper_of_isProjectiveMorphism w.g.f w.g.projective.1
  have := w.cg.2.1
  have := IsNormal.stalk_normal z
  apply exists_isIso_restrict_of_finite_fiber_of_normal w.g.f w.g.birational z
  have hs (y x : t.X.S) (hy : w.g.f y = z) (hx : w.g.f x = z) : x ⤳ y := by
    rw [specializes_iff_mem_closure, mem_closure_iff]
    intro V hV hyV
    obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (show y ∈ (⟨V, hV⟩ : t.X.S.Opens) from hyV)
    refine ⟨x, hUV ?_, rfl⟩
    by_contra hxU
    obtain ⟨E, he, hEx⟩ := complementPrime (W := t.X) U hU ⟨y, hyU⟩ x hxU
    have hp : w.g.f E.val ⤳ w.g.f y := (hEx.map w.g.f.continuous).trans
      (specializes_of_eq (hx.trans hy.symm))
    have hh := lift_through w.f s.pair.1.2.1.1 w.cf.2.1 s.fac w.g t.pair.1.2.1.1
      w.small y (hy.symm ▸ hi) E hp
    exact he (hh.mem_open U.isOpen hyU)
  exact Set.Subsingleton.finite (fun y hy x hx => ((hs x y hx hy).antisymm (hs y x hy hx)).eq)

end BCHM.Directed
end
