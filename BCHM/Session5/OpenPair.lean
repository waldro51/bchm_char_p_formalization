module

public import BCHM.Session5.LocalNegativity
public import BCHM.Session3.Exterior
public import BCHM.Session5.DesErrors
public import BCHM.Session2.DilutionRegular
import BCHM.Session2.Sections
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap

/-! Restriction of a log smooth klt pair to an open subscheme. The
function field is unchanged and the same local frames and equations work. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X W U : Variety k}
attribute [local instance] Variety.scalars

theorem openField (i : W.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i] :
    Function.Surjective (dominantFunctionFieldMap i) := by
  intro s
  let y := genericPoint W.S
  obtain ⟨a,ha⟩ := (asIso (i.stalkMap y)).commRingCatIsoToRingEquiv.surjective s
  refine ⟨algebraMap _ X.S.functionField a,?_⟩
  rw [dominantFunctionFieldMap_algebraMap]
  change W.S.presheaf.stalkSpecializes (specializes_refl y) _ = _
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact ha

theorem openConstants (i : W.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    (hk : i ≫ X.toSpec = W.toSpec) (c : k) :
    dominantFunctionFieldMap i (algebraMap k X.F c) = algebraMap k W.F c := by
  let t := (Scheme.ΓSpecIso (CommRingCat.of k)).inv c
  obtain ⟨x⟩ := (inferInstance : Nonempty W.S)
  change dominantFunctionFieldMap i (X.S.germToFunctionField ⊤ (X.toSpec.appTop t)) =
    W.S.germToFunctionField ⊤ (W.toSpec.appTop t)
  rw [← X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (i x)),
    dominantFunctionFieldMap_algebraMap,i.germ_stalkMap_apply]
  change algebraMap (W.S.presheaf.stalk x) W.S.functionField
    (W.S.presheaf.germ ⊤ x (Opens.mem_top _) ((i ≫ X.toSpec).appTop t)) = _
  rw [hk,W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x)]

theorem openRegularIff (i : W.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    (x : W.S) (f : X.F) :
    dominantFunctionFieldMap i f ∈ Set.range (algebraMap (W.S.presheaf.stalk x) W.S.functionField) ↔
      f ∈ Set.range (algebraMap (X.S.presheaf.stalk (i x)) X.S.functionField) := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨s,rfl⟩ := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv.surjective t
    exact ⟨s,(dominantFunctionFieldMap i).injective
      ((dominantFunctionFieldMap_algebraMap i x s).trans ht)⟩
  · rintro ⟨s,rfl⟩
    exact ⟨_,(dominantFunctionFieldMap_algebraMap i x s).symm⟩

/-- The valuation of a transported differential frame is unchanged. -/
theorem openCanonical [PerfectField k] (j : W.S ⟶ X.S) [IsOpenImmersion j]
    (hk : j ≫ X.toSpec = W.toSpec) {K : Divisor X} (hK : IsCanonical K) :
    IsCanonical (openDiv j K) := by
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)⟩
  let e : X.F ≃ₐ[k] W.F := AlgEquiv.ofCommutes
    (RingEquiv.ofBijective (dominantFunctionFieldMap j)
      ⟨(dominantFunctionFieldMap j).injective,openField j⟩) (openConstants j hk)
  obtain ⟨n,hn,ω,hω,ht⟩ := hK
  have hn' : topologicalKrullDim W.S = n := by
    rw [W.genericDimension.2, ← e.trdeg_eq, ← X.genericDimension.2, hn]
  obtain ⟨g, hsmul, hd⟩ := exterior_transport e n
  have hnz : g ω ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_nonzero_wedge (fun x : W.F => x)
      (KaehlerDifferential.span_range_derivation k W.F) (W.topLine n hn')
    obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω
      (exteriorPower.ιMulti X.F n fun i => KaehlerDifferential.D k X.F (e.symm (s i)))
    have he := hd fun i => e.symm (s i)
    simp only [← hr, hsmul, AlgEquiv.apply_symm_apply] at he
    intro h
    exact hs (by simpa [h] using he.symm)
  have hinj : Function.Injective g := by
    intro x y h
    obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω x
    obtain ⟨s, rfl⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω y
    rw [hsmul, hsmul] at h
    rw [e.injective ((smul_left_injective W.F hnz) h)]

  refine ⟨n,hn',g ω,hnz,fun E => ?_⟩
  let P := primeInclusion j E
  obtain ⟨m,hm,hs⟩ := ht P
  refine ⟨m,hm,?_⟩
  change IsLeast (frameOrders E (g ω)) _
  suffices he : frameOrders E (g ω) = frameOrders P ω by rwa [he]
  have hord (f : X.F) : ord E (e f) = ord P f :=
    ord_dominantFunctionFieldMap_of_isOpenImmersion j f E.val
  ext z
  constructor
  · rintro ⟨s, r, hs, hr, hv, rfl⟩
    refine ⟨fun i => e.symm (s i), e.symm r, fun i => ?_,
      (map_ne_zero_iff _ e.symm.injective).mpr hr, hinj ?_, ?_⟩
    · apply (openRegularIff j E.val _).mp
      change e (e.symm (s i)) ∈ _
      rw [e.apply_symm_apply]
      exact hs i
    · rw [hd, hsmul]
      simpa only [AlgEquiv.apply_symm_apply] using hv
    · rw [← hord]
      rw [e.apply_symm_apply]
  · rintro ⟨s, r, hs, hr, hv, rfl⟩
    exact ⟨fun i => e (s i), e r, fun i => (openRegularIff j E.val _).mpr (hs i),
      (map_ne_zero_iff _ e.injective).mpr hr, by rw [← hd, hv, hsmul],
      (hord r).symm⟩

theorem openSNC (i : W.S ⟶ X.S) [IsOpenImmersion i]
    {B : Divisor X} (x : W.S) (hb : SNCAt B (i x)) : SNCAt (openDiv i B) x := by
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty i)⟩
  obtain ⟨hr,n,t,hn,hs,j,hj,he⟩ := hb
  let e := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv
  let a : {P : Prime W // openDiv i B P ≠ 0 ∧ x ∈ P.locus} →
      {P : Prime X // B P ≠ 0 ∧ i x ∈ P.locus} :=
    fun P => ⟨primeInclusion i P.val,P.property.1,specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr P.property.2).map i.continuous)⟩
  refine ⟨IsRegularLocalRing.of_ringEquiv e,n,e ∘ t,e.ringKrullDim.symm.trans hn,?_,
    j ∘ a, hj.comp (fun _ _ h => Subtype.ext ((primeInclusion i).injective
      (congrArg Subtype.val h))),?_⟩
  · rw [Set.range_comp]
    exact (Ideal.map_span (f := e.toRingHom) (s := Set.range t)).symm.trans
      (by rw [hs]; exact IsLocalRing.map_maximalIdeal_of_surjective _ e.surjective)
  · intro P
    obtain ⟨A,hA,hz,ht⟩ := he (a P)
    let s := t (j (a P))
    let f := algebraMap _ X.S.functionField s
    have heq : algebraMap _ W.S.functionField (e s) = dominantFunctionFieldMap i f :=
      (dominantFunctionFieldMap_algebraMap i x s).symm
    change LocalEquation P.val.divisor x (algebraMap _ W.S.functionField (e s))
    rw [heq]
    refine ⟨i ⁻¹ᵁ A,hA,(map_ne_zero (dominantFunctionFieldMap i)).mpr hz,fun Q hQ => ?_⟩
    have hd : P.val.divisor Q = (a P).val.divisor (primeInclusion i Q) := by
      simp [Prime.divisor,a,Finsupp.single_apply,(primeInclusion i).injective.eq_iff]
    rw [hd,ht (primeInclusion i Q) hQ]
    exact congrArg Int.cast (ord_dominantFunctionFieldMap_of_isOpenImmersion i f Q.val).symm

theorem openKlt [IsAlgClosed k] (i : W.S ⟶ X.S) [IsOpenImmersion i]
    (hi : i ≫ X.toSpec = W.toSpec) (hw : IsNormal W.S) {K B : Divisor X}
    (hk : KltPair K B) (hs : ∀ x, SNCAt B x) :
    KltPair (openDiv i K) (openDiv i B) := by
  have hK := openCanonical i hi hk.1.2.1
  have hd : RCartier (openDiv i K + openDiv i B) :=
    Dilution.realCartierOnRegular hw (fun x => (openSNC i x (hs _)).1) _
  have hsub : SubPair (openDiv i K) (openDiv i B) := ⟨hw,hK,hd⟩
  refine ⟨hsub,fun P => hk.2.1 (primeInclusion i P),
    (kltOnResolution _ _ hsub (Modification.identity W) hw _ _ hK
      (fun _ _ h => congrArg (openDiv i K) (Subtype.ext h)) (pullsIdentity hw hd)
      (fun x => openSNC i x (hs _))).mpr ?_⟩
  intro P
  exact Klt.bound hk.1 hk.2.2 (Modification.identity X) hk.1.1 K B hk.1.2.1
    (fun _ _ h => congrArg K (Subtype.ext h)) (pullsIdentity hk.1.1 hk.1.2.2)
    (primeInclusion i P)

theorem Regular.factorial (hx : IsNormal X.S) (hr : Regular X) : QFactorial X := by
  intro D hd
  refine ⟨1,one_pos,?_⟩
  rw [one_smul]
  choose m hm using hd
  have he : D = ∑ P ∈ D.support, m P • P.divisor := by
    conv_lhs => rw [← D.sum_single]
    apply Finset.sum_congr rfl
    intro P _
    ext Q
    by_cases h : P = Q <;> simp [Prime.divisor,h,hm,zsmul_eq_mul]
  rw [he]
  exact Comparison.cartierSum _ _
    (fun P => Comparison.cartierInt (Dilution.primeCartierOnRegular hx hr P) _)

end BCHM.NV
end
