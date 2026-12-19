module

public import BCHM.Session2.FiniteCover
public import BCHM.Divisors
import BCHM.Bridge
import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Locality for the section algebra of a small modification. Over an
isomorphism neighbourhood an equation for one multiple gives the
multiplication map. The remaining opens can be tested on any small model
of the same base open. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.WallGeneration
variable {k : Type u} [Field k] {X Y V W : Variety k}

theorem fromEquation [IsAlgClosed k] (a : Modification X V) (hx : IsNormal X.S)
    (D : Divisor X) (U : V.S.Opens) (r : ℕ) (hr : 0 < r) (t : X.F) (ht : t ≠ 0)
    (he : ∀ P : Prime X, a.f P.val ∈ U → (r • D) P = (ord P t : ℝ)) :
    LocalFG a.f D U := by
  intro O ho hO
  apply Residues.finiteOnOpen (π := a.f) (V := O.val) (D := D) (r := r) hx
    (fun m => finiteFixedDegree a.projective hx D m O) _
    (splitByResidue (π := a.f) D r hr O.val)
  intro j
  have h (P : Prime X) (hP : P.val ∈ a.f ⁻¹ᵁ O.val) : (r : ℝ) * D P = (ord P t : ℝ) := by
    simpa [nsmul_eq_mul] using he P (hO hP)
  refine ⟨0,fun n _ s hs => ⟨1,fun _ => t⁻¹,fun _ => t*s,fun i => ⟨?_,?_⟩,?_⟩⟩
  · apply (unroundedSectionTest _ _ _ _ (inv_ne_zero ht)).mpr
    intro P hp
    rw [h P hp,ord,ord,Scheme.ord_inv,Int.cast_neg,neg_add_cancel]
  · by_cases h0 : s = 0
    · exact .inl (by rw [h0,mul_zero])
    apply (unroundedSectionTest _ _ _ _ (mul_ne_zero ht h0)).mpr
    intro P hp
    have hm := (unroundedSectionTest _ _ _ _ h0).mp hs P hp
    rw [ord,Scheme.ord_mul ht h0,Int.cast_add,← show _ = (X.S.ord t P.val : ℝ) from h P hp]
    unfold ord at hm
    push_cast at hm ⊢
    linarith
  · simp [ht]

theorem nearIso [IsAlgClosed k] (a : Modification X V) (hx : IsNormal X.S)
    (D : Divisor X) (hd : QCartier D) (x : V.S) (h : IsoAt a.f x) :
    ∃ U : V.S.Opens, x ∈ U ∧ LocalFG a.f D U := by
  obtain ⟨U,hxU,hi⟩ := h
  obtain ⟨y,hy⟩ := Resolution.surjective a x
  obtain ⟨m,hm,hc⟩ := hd
  obtain ⟨A,t,ha,ht,he⟩ := hc y
  have := isProper_of_isProjectiveMorphism _ a.projective.1
  let B := a.f '' (A : Set X.S)ᶜ
  have hb : IsClosed B := a.f.isClosedMap _ (isClosed_compl_iff.mpr A.isOpen)
  refine ⟨⟨Bᶜ,hb.isOpen_compl⟩,?_,fromEquation a hx D _ m hm t ht fun P hp => he P ?_⟩
  · rintro ⟨z,hz,hz'⟩
    have heq : a.f z = a.f y := hz'.trans hy.symm
    have hyU : y ∈ a.f ⁻¹ᵁ U := by change a.f y ∈ U; rwa [hy]
    have hzU : z ∈ a.f ⁻¹ᵁ U := by change a.f z ∈ U; rwa [hz']
    have hzy : (⟨z,hzU⟩ : a.f ⁻¹ᵁ U) = ⟨y,hyU⟩ := by
      apply (a.f ∣_ U).homeomorph.injective
      apply Subtype.ext
      exact (morphismRestrict_base_coe a.f U ⟨z,hzU⟩).trans
        (heq.trans (morphismRestrict_base_coe a.f U ⟨y,hyU⟩).symm)
    have hzy' : z = y := congrArg Subtype.val hzy
    exact hz (hzy'.symm ▸ ha)
  · by_contra hP
    exact hp ⟨_,hP,rfl⟩

private theorem restrictField (j : W.S ⟶ V.S) [IsOpenImmersion j] [IsDominant j]
    (U : V.S.Opens) [Nonempty U] [Nonempty (j ⁻¹ᵁ U)] (s : Γ(V.S,U)) :
    functionFieldEquiv_openImmersion j (V.S.germToFunctionField U s) =
      W.S.germToFunctionField _ (j.app U s) := by
  have he := RingHom.congr_fun
    (Stacks.Chow.appLE_germToFunctionField_commutes j U (j ⁻¹ᵁ U) le_rfl) s
  simp only [Scheme.Hom.appLE,homOfLE_refl,op_id,CategoryTheory.Functor.map_id,
    Category.comp_id,RingHom.comp_apply] at he
  exact he.symm

/-- Pull relative sections over an affine of the original base into a
small model over a base open. -/
private theorem sectionIff (a : Modification X V) (hv : IsNormal V.S) (ha : Small a)
    (b : Modification Y W) (hw : IsNormal W.S) (hb : Small b)
    (j : W.S ⟶ V.S) [IsOpenImmersion j] [IsDominant j]
    (D : Divisor X) (G : Divisor Y)
    (he : ∀ P : Prime X, ∀ Q : Prime Y, a.f P.val = j (b.f Q.val) → D P = G Q)
    (U : V.S.Opens) (hu : U ≤ j.opensRange) (m : ℕ) (s : V.F) :
    IsSection D (a.f ⁻¹ᵁ U) m (a.pull s) ↔
      IsSection G (b.f ⁻¹ᵁ (j ⁻¹ᵁ U)) m (b.pull (functionFieldEquiv_openImmersion j s)) := by
  by_cases hz : s = 0
  · simp [hz,IsSection]
  have hn := (map_ne_zero_iff _ a.pull.injective).mpr hz
  have hn' := (map_ne_zero_iff _ b.pull.injective).mpr
    ((map_ne_zero_iff _ (functionFieldEquiv_openImmersion j).injective).mpr hz)
  rw [unroundedSectionTest _ _ _ _ hn,unroundedSectionTest _ _ _ _ hn']
  have h (P : Prime X) (Q : Prime Y) (e : a.f P.val = j (b.f Q.val)) :
      ord P (a.pull s) = ord Q (b.pull (functionFieldEquiv_openImmersion j s)) := by
    rw [ord,ord,Resolution.ord_pull a hv P.val (ha P),
      Resolution.ord_pull b hw Q.val (hb Q),e]
    exact (ord_dominantFunctionFieldMap_of_isOpenImmersion j s _).symm
  constructor
  · intro hs Q hQ
    let R : Prime V :=
      ⟨j (b.f Q.val),(coheight_eq_of_isOpenImmersion (f := j)).trans (hb Q)⟩
    obtain ⟨P,hP,_⟩ := a.primeOver hv R
    rw [← h P Q hP,← he P Q hP]
    exact hs P (show a.f P.val ∈ U by rw [hP]; exact hQ)
  · intro hs P hP
    obtain ⟨w,hw'⟩ : ∃ w : W.S, j w = a.f P.val := hu hP
    let R : Prime W := ⟨w,by rw [← coheight_eq_of_isOpenImmersion j,hw',ha P]⟩
    obtain ⟨Q,hQ,_⟩ := b.primeOver hw R
    have e : a.f P.val = j (b.f Q.val) := by rw [hQ]; exact hw'.symm
    rw [h P Q e,he P Q e]
    exact hs Q (show j (b.f Q.val) ∈ U by rw [← e]; exact hP)

private def Span {A : Type u} [Field A] (R B : Set (Polynomial A)) : Prop :=
  ∃ G : Set (Polynomial A), G.Finite ∧ G ⊆ R ∧ R = (Subring.closure (B ∪ G) : Set _)

private theorem spanAlong {A B : Type u} [Field A] [Field B]
    {R S : Set (Polynomial A)} {T U : Set (Polynomial B)}
    (e : Polynomial A ≃+* Polynomial B)
    (hr : e '' R = T) (hs : e '' S = U) (h : Span R S) : Span T U := by
  obtain ⟨G,hg,hg',he⟩ := h
  refine ⟨e '' G,hg.image _,(Set.image_mono hg').trans hr.le,?_⟩
  rw [← hr,he,← hs,← Set.image_union]
  exact congrArg (fun H : Subring (Polynomial B) => (H : Set (Polynomial B)))
    (RingHom.map_closure e.toRingHom (S ∪ G))

private theorem finiteIff (a : Modification X V) (hv : IsNormal V.S) (ha : Small a)
    (b : Modification Y W) (hw : IsNormal W.S) (hb : Small b)
    (j : W.S ⟶ V.S) [IsOpenImmersion j] (D : Divisor X) (G : Divisor Y)
    (he : ∀ P : Prime X, ∀ Q : Prime Y, a.f P.val = j (b.f Q.val) → D P = G Q)
    (U : V.S.Opens) [Nonempty U] [Nonempty (j ⁻¹ᵁ U)] (hu : U ≤ j.opensRange)
    [Nonempty (a.f ⁻¹ᵁ U)] [Nonempty (b.f ⁻¹ᵁ (j ⁻¹ᵁ U))] :
    Span (SectionAlgebra a.f D U)
      (Set.range fun s : Γ(V.S,U) => C (Residues.scalar a.f U s)) ↔
    Span (SectionAlgebra b.f G (j ⁻¹ᵁ U))
      (Set.range fun s : Γ(W.S,j ⁻¹ᵁ U) => C (Residues.scalar b.f (j ⁻¹ᵁ U) s)) := by
  have : IsDominant j := ((tfae_isDominant_of_isIntegral j).out 1 2).mpr
    (genericPoint_eq_of_isOpenImmersion j)
  let σ := a.pull.symm.trans ((functionFieldEquiv_openImmersion j).trans b.pull)
  let e := Polynomial.mapEquiv σ
  have hi : e '' SectionAlgebra a.f D U = SectionAlgebra b.f G (j ⁻¹ᵁ U) := by
    ext q
    obtain ⟨p,rfl⟩ := e.surjective q
    simp only [Set.mem_image,e.injective.eq_iff,exists_eq_right]
    change (∀ n, IsSection D (a.f ⁻¹ᵁ U) n (p.coeff n)) ↔
      ∀ n, IsSection G (b.f ⁻¹ᵁ (j ⁻¹ᵁ U)) n ((Polynomial.map σ.toRingHom p).coeff n)
    simp only [Polynomial.coeff_map]
    apply forall_congr'
    intro n
    have h := sectionIff a hv ha b hw hb j D G he U hu n (a.pull.symm (p.coeff n))
    rw [a.pull.apply_symm_apply] at h
    exact h
  have hs : e '' Set.range (fun s : Γ(V.S,U) => C (Residues.scalar a.f U s)) =
      Set.range (fun s : Γ(W.S,j ⁻¹ᵁ U) => C (Residues.scalar b.f (j ⁻¹ᵁ U) s)) := by
    have := j.isIso_app U hu
    have h (s : Γ(V.S,U)) : e (C (Residues.scalar a.f U s)) =
        C (Residues.scalar b.f (j ⁻¹ᵁ U) (j.app U s)) := by
      change Polynomial.map σ.toRingHom (C (X.S.germToFunctionField _ (a.f.app U s))) =
        C (Y.S.germToFunctionField _ (b.f.app _ (j.app U s)))
      rw [← FiniteCover.scalarEq a U,← FiniteCover.scalarEq b (j ⁻¹ᵁ U)]
      change Polynomial.map σ.toRingHom (C (a.pull (V.S.germToFunctionField U s))) =
        C (b.pull (W.S.germToFunctionField _ (j.app U s)))
      rw [Polynomial.map_C,← restrictField j U s]
      change C (b.pull (functionFieldEquiv_openImmersion j (a.pull.symm (a.pull _)))) = _
      rw [a.pull.symm_apply_apply]
    ext q
    constructor
    · rintro ⟨_,⟨s,rfl⟩,rfl⟩
      exact ⟨_,(h s).symm⟩
    · rintro ⟨s,rfl⟩
      obtain ⟨t,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp
        (inferInstance : IsIso (j.app U))).2 s
      exact ⟨_,⟨t,rfl⟩,h t⟩
  refine ⟨spanAlong e hi hs,spanAlong e.symm ?_ ?_⟩
  · rw [← hi,Set.image_image]
    simp
  · rw [← hs,Set.image_image]
    simp

theorem ofOpen (a : Modification X V) (hv : IsNormal V.S) (ha : Small a)
    (b : Modification Y W) (hw : IsNormal W.S) (hb : Small b)
    (j : W.S ⟶ V.S) [IsOpenImmersion j] (D : Divisor X) (G : Divisor Y)
    (he : ∀ P : Prime X, ∀ Q : Prime Y, a.f P.val = j (b.f Q.val) → D P = G Q)
    (hfg : FinitelyGeneratedOver b.f G) : LocalFG a.f D j.opensRange := by
  intro U hU hu
  obtain ⟨x,hx⟩ := Classical.choice hU
  have : Nonempty U.val := ⟨⟨a.f x,hx⟩⟩
  obtain ⟨w,hw'⟩ : ∃ w, j w = a.f x := hu hx
  have : Nonempty (j ⁻¹ᵁ U.val) := ⟨⟨w,show j w ∈ U.val by rw [hw']; exact hx⟩⟩
  obtain ⟨y,hy⟩ := Resolution.surjective b w
  have : Nonempty (b.f ⁻¹ᵁ (j ⁻¹ᵁ U.val)) :=
    ⟨⟨y,show j (b.f y) ∈ U.val by rw [hy,hw']; exact hx⟩⟩
  apply (finiteIff a hv ha b hw hb j D G he U.val hu).mpr
  exact hfg ⟨_,j.isAffineOpen_iff_of_isOpenImmersion.mp
    (by rw [j.image_preimage_eq_opensRange_inf,inf_eq_right.mpr
          (show U.val ≤ j.opensRange from hu)]; exact U.property)⟩

theorem restrict (a : Modification X V) (hv : IsNormal V.S) (ha : Small a)
    (b : Modification Y W) (hw : IsNormal W.S) (hb : Small b)
    (j : W.S ⟶ V.S) [IsOpenImmersion j] (D : Divisor X) (G : Divisor Y)
    (he : ∀ P : Prime X, ∀ Q : Prime Y, a.f P.val = j (b.f Q.val) → D P = G Q)
    (Z : Set V.S) (hfg : LocalFG a.f D Z) : LocalFG b.f G (j ⁻¹' Z) := by
  intro U hU hu
  obtain ⟨y,hy⟩ := Classical.choice hU
  let O := j ''ᵁ U.val
  have hO : j (b.f y) ∈ O := ⟨_,hy,rfl⟩
  have : Nonempty O := ⟨⟨_,hO⟩⟩
  obtain ⟨x,hx⟩ := Resolution.surjective a (j (b.f y))
  have : Nonempty (a.f ⁻¹ᵁ O) := ⟨⟨x,show a.f x ∈ O by rwa [hx]⟩⟩
  have : Nonempty (j ⁻¹ᵁ O) := ⟨⟨_,hO⟩⟩
  have h (Q : W.S.Opens) (heQ : j ⁻¹ᵁ O = Q) [Nonempty (b.f ⁻¹ᵁ Q)] :
      Span (SectionAlgebra b.f G Q)
        (Set.range fun s : Γ(W.S,Q) => C (Residues.scalar b.f Q s)) := by
    subst Q
    apply (finiteIff a hv ha b hw hb j D G he O (j.image_le_opensRange U.val)).mp
    apply hfg ⟨O,j.isAffineOpen_iff_of_isOpenImmersion.mpr U.property⟩
    rintro _ ⟨w,hw',rfl⟩
    exact hu hw'
  exact h U.val (j.preimage_image_eq _)

theorem overExceptional [IsAlgClosed k] (a : Modification X V) (hx : IsNormal X.S) (hv : IsNormal V.S)
    (ha : Small a) (P : Prime X) (hp : QCartier P.divisor)
    (j : W.S ⟶ V.S) [IsOpenImmersion j] (hw : IsNormal W.S)
    (hj : ∀ y : V.S, ¬ IsoAt a.f y → y ∈ Set.range (⇑j))
    (E : Prime W) (he : j E.val = a.f P.val)
    (hfg : FinitelyGeneratedOver (X := W) (U := W) (𝟙 W.S) E.divisor) :
    FinitelyGeneratedOver a.f P.divisor := by
  apply FiniteCover.glue hx
  intro y
  by_cases hi : IsoAt a.f y
  · exact nearIso a hx _ hp y hi
  refine ⟨j.opensRange,hj y hi,ofOpen a hv ha (Modification.identity W) hw
    (fun Q => Q.property) j _ E.divisor ?_ hfg⟩
  intro R Q h
  change a.f R.val = j Q.val at h
  have heq : P = R ↔ E = Q := by
    constructor
    · rintro rfl
      exact Subtype.ext (j.isOpenEmbedding.injective (he.trans h))
    · rintro rfl
      exact (a.primeOver hv ⟨_,ha P⟩).unique rfl (h.trans he)
  simp only [Prime.divisor,Finsupp.single_apply,heq]

theorem ofIso [IsAlgClosed k] (a : Modification X V) (hx : IsNormal X.S) (hi : IsIso a.f)
    (D : Divisor X) (hd : QCartier D) : FinitelyGeneratedOver a.f D :=
  FiniteCover.glue hx a D fun x => nearIso a hx _ hd x ⟨⊤,trivial,inferInstance⟩

end BCHM.Comparison.WallGeneration
end
end
