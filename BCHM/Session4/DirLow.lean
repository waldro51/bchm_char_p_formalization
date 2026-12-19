module

public import BCHM.Session4.ExRationalLC
public import BCHM.Types.Directed
import Mathlib.Tactic.Ring
import BCHM.Session4.NonLocus
import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import BCHM.Session4.DirSupport
import BCHM.Session2.DilutionRegular

/-! The reduced support of a simple normal crossings divisor satisfies
the strict local condition needed to preserve the dlt open in resolution. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4
variable {k : Type u} [Field k] {X Y : Variety k}

private theorem inf_spans {R : Type*} [CommRing R] {n : ℕ} (t : Fin n → R)
    (hp : ∀ i, _root_.Prime (t i)) (I : Finset (Fin n)) (i : Fin n) :
    ∃ J : Finset (Fin n), Ideal.span {t i} ⊓ Ideal.span {∏ j ∈ I, t j} =
      Ideal.span {∏ j ∈ J, t j} := by
  by_cases hd : t i ∣ ∏ j ∈ I, t j
  · exact ⟨I,inf_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr hd)⟩
  have hi : i ∉ I := fun h => hd (Finset.dvd_prod_of_mem t h)
  refine ⟨insert i I,?_⟩
  rw [Finset.prod_insert hi]
  ext z
  rw [Ideal.mem_inf,Ideal.mem_span_singleton,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  refine ⟨?_,fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩⟩
  rintro ⟨hz,a,rfl⟩
  obtain ⟨b,hb⟩ := ((hp i).dvd_or_dvd hz).resolve_left hd
  exact ⟨b,by rw [hb,mul_left_comm,mul_assoc]⟩

private theorem inf_vanishing (x : X.S) (A : X.S.affineOpens) (hx : x ∈ A.1)
    (B C : Closeds X.S) :
    IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal (B ⊔ C)) x =
      IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal B) x ⊓
      IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal C) x := by
  rw [Scheme.IdealSheafData.vanishingIdeal_sup]
  simp_rw [IdealSheafData.stalk_eq_map_germ _ x A hx]
  exact @IsLocalization.map_inf _ _ (A.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (X.S.presheaf.stalk x) _ (X.S.presheaf.algebra_section_stalk ⟨x,hx⟩)
    (A.2.isLocalization_stalk ⟨x,hx⟩) _ _

theorem strict_of_snc (hx : IsNormal X.S) (B : Divisor X) (x : X.S) (h : SNCAt B x) :
    StrictAt X.S ⟨support B,supportClosed _⟩ x := by
  obtain ⟨hreg,n,t,hd,ht,j,_,hj⟩ := h
  obtain ⟨V,hV,hxV,_⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.S.Opens) from trivial)
  let A : X.S.affineOpens := ⟨V,hV⟩
  have := hreg
  let S := X.S.presheaf.stalk x
  have hp (i : Fin n) : _root_.Prime (t i) := by
    let xs := List.ofFn t
    have hgen : Ideal.ofList xs = IsLocalRing.maximalIdeal S := by
      unfold Ideal.ofList
      rw [← ht]
      congr 1
      ext z
      simp [xs,List.mem_ofFn]
    have hlen : xs.length = (IsLocalRing.maximalIdeal S).spanFinrank := by
      rw [List.length_ofFn]
      exact_mod_cast hd.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm
    exact IsRegularLocalRing.prime_of_mem_of_ofList_eq_maximalIdeal hgen hlen
      (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let C (P : Prime X) := Closeds.closure {P.val}
  have hloc (P : Prime X) (hP : P ∈ B.support) (hp' : x ∈ P.locus) :
      ∃ i, IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal (C P)) x =
        Ideal.span {t i} := by
    let Q : {P : Prime X // B P ≠ 0 ∧ x ∈ P.locus} :=
      ⟨P,Finsupp.mem_support_iff.mp hP,hp'⟩
    let i := j Q
    have hsp := specializes_iff_mem_closure.mpr hp'
    let : Algebra S (X.S.presheaf.stalk P.val) :=
      (X.S.presheaf.stalkSpecializes hsp).hom.toAlgebra
    let q : Ideal S := (IsLocalRing.maximalIdeal (X.S.presheaf.stalk P.val)).under S
    have : q.IsPrime := Ideal.comap_isPrime _ _
    have hq : IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal (C P)) x = q :=
      closureIdealInStalk A hxV hsp
    have hq1 : q.height = 1 := heightOneIdeal P hsp
    refine ⟨i,hq.trans (Ideal.eq_span_singleton_of_height_eq_one hq1 ?_ (hp i))⟩
    have := primeStalkDVR hx P
    let z := X.S.presheaf.stalkSpecializes hsp (t i)
    have hz : z ≠ 0 := by
      intro hz
      have he := compatibleGerm P hsp (t i)
      rw [show X.S.presheaf.stalkSpecializes hsp (t i) = 0 from hz,map_zero] at he
      exact (hp i).ne_zero ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp he.symm)
    apply (Scheme.mem_maximalIdeal_iff_one_le_ord hz).mpr
    unfold z
    rw [compatibleGerm P hsp]
    obtain ⟨U,hu,_,he⟩ := hj Q
    have ho := he P (hsp.mem_open U.isOpen hu)
    change P.divisor P = (ord P (algebraMap S X.S.functionField (t i)) : ℝ) at ho
    simp [Prime.divisor] at ho
    exact_mod_cast ho.le
  have hs (F : Finset (Prime X)) (hF : F ⊆ B.support) :
      ∃ I : Finset (Fin n), IdealSheafData.stalk
        (Scheme.IdealSheafData.vanishingIdeal (F.sup C)) x = Ideal.span {∏ i ∈ I,t i} := by
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨∅,?_⟩
      rw [IdealSheafData.stalk_eq_map_germ _ x A hxV]
      simp [Ideal.map_top]
    | @insert P F hP ih =>
      obtain ⟨I,hI⟩ := ih ((Finset.subset_insert _ _).trans hF)
      rw [Finset.sup_insert,inf_vanishing x A hxV,hI]
      by_cases hm : x ∈ P.locus
      · obtain ⟨i,hi⟩ := hloc P (hF (Finset.mem_insert_self _ _)) hm
        rw [hi]
        exact inf_spans t hp I i
      have htop : IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal (C P)) x = ⊤ := by
        apply (IdealSheafData.stalk_eq_top_iff_not_mem_support _ _).mpr
        change x ∉ ((Scheme.IdealSheafData.vanishingIdeal (C P)).support : Set X.S)
        rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
        exact hm
      exact ⟨I,by rw [htop,top_inf_eq]⟩
  obtain ⟨I,hI⟩ := hs _ (Finset.Subset.refl B.support)
  refine ⟨hreg,A,hxV,n,t,I,hd,ht,?_⟩
  have he : B.support.sup C = (⟨support B,supportClosed _⟩ : Closeds X.S) := by
    suffices ∀ F : Finset (Prime X), ((F.sup C : Closeds X.S) : Set X.S) = ⋃ P ∈ F, P.locus from
      SetLike.coe_injective (this B.support)
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert P F hF ih =>
      rw [Finset.sup_insert,Closeds.coe_sup,ih]
      simp [C,Prime.locus]
  rw [← IdealSheafData.stalk_eq_map_germ,← he,hI]

end BCHM.Directed
end

/-! The strict subunit discrepancy count on the klt locus of a dlt pair. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4
variable {k : Type u} [Field k] {X W : Variety k}

theorem codim_of_iso (a : Modification W X) (E : Prime W)
    (h : IsoAt a.f (a.f E.val)) : Order.coheight (a.f E.val) = 1 := by
  obtain ⟨V,hV,hiso⟩ := h
  let Q : (a.f ⁻¹ᵁ V).toScheme := ⟨E.val,hV⟩
  calc
    _ = Order.coheight ((a.f ∣_ V) Q) := by
        rw [← morphismRestrict_base_coe a.f V Q]
        exact coheight_eq_of_isOpenImmersion V.ι
    _ = Order.coheight Q := coheight_eq_of_isOpenImmersion (a.f ∣_ V)
    _ = Order.coheight E.val := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι).symm
    _ = 1 := E.property

variable [IsAlgClosed k]

/-- A resolution preserving the dlt open has no exceptional prime of
coefficient one. -/
theorem resolve_dlt_pencil_iso {p : ℕ} [CharP k p] (hp : p.Prime)
    {K B : Divisor X} (h : Dlt K B) (A : Divisor X) (ha : RCartier A)
    (hsupp : 0 ≤ A) (hfrac : A ≤ Fraction B) :
    ∃ (W : Variety k) (a : Modification W X) (L G : Divisor W), SubPair L G ∧
      PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧ (∀ x, SNCAt G x) ∧
      (∀ E, G E ≤ 1) ∧ (∀ E, G E = 1 → ∃ P, B P = 1 ∧ a.f E.val = P.val) ∧
      (∀ (v : Place X), LogDiscrepancy v.a K B v.E 0 → IsoAt a.f v.center) ∧
      ∃ H, PullsTo a A H ∧ (∀ E, G E = 1 → H E = 0) ∧
        ∀ t : ℝ, ∀ x, SNCAt (G+t • H) x := by
  let : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨support B,supportClosed B⟩
  have hnot : Z ≠ ⊤ := by
    intro he
    have hmem : genericPoint X.S ∈ support B := show genericPoint X.S ∈ Z from by rw [he]; trivial
    obtain ⟨Q,_,hQ⟩ := Set.mem_iUnion₂.mp hmem
    have heq : Q.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hQ).antisymm (genericPoint_specializes _)).eq
    have hh := Q.property
    rw [heq,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hh
    exact zero_ne_one hh
  let M : Markings X :=
    ⟨{Z},fun z hz => (Finset.mem_singleton.mp hz).symm ▸ hnot,∅,by simp,∅,∅,by simp⟩
  have hM : M.closedUnion = Z := by simp [M,Markings.closedUnion]
  obtain ⟨V,hV,hzero⟩ := h.2
  have hX := h.1.2.1
  have hgood : M.GoodOn V := by
    refine ⟨fun x hx => ?_,by simp [M],by simp [M],by simp [M]⟩
    rw [hM]
    exact strict_of_snc hX.1 B x (hV x hx)
  obtain ⟨W,a,hi,hw,_,_,_,⟨T,hT,hlocus,hstrict⟩,_⟩ :=
    simultaneousResolution hfrob hX.1 M V hgood
  obtain ⟨L,⟨hL,hl⟩,_⟩ := canonicalLift a hX.1 hw K hX.2.1
  obtain ⟨J,hJ,hc,hj⟩ := pullbackExists hX.1 hw a _ hX.2.2
  let G := J-L
  have hG : PullsTo a (K+B) (L+G) := by simpa [G] using hJ
  have ht (E : Prime W) (P : Prime X) (he : a.f E.val = P.val) : G E = B P := by
    simp [G,hj P E he,hl P E he]
  have he (E : Prime W) : LogDiscrepancy a K B E (1-G E) :=
    ⟨L,hL,hl,by simpa only [Finsupp.add_apply,show 1+L E-(1-G E) = L E+G E by ring] using hG E⟩
  obtain ⟨H,hH,_,hH'⟩ := pullbackExists hX.1 hw a A ha
  have hzeroA (P : Prime X) (hP : B P = 1 ∨ B P = 0) : A P = 0 := by
    refine le_antisymm ((hfrac P).trans ?_) (hsupp P)
    rcases hP with hP|hP <;> simp [Fraction,hP]
  have hsnc (t : ℝ) (x : W.S) : SNCAt (G+t • H) x := by
    apply sncAtOfStrictAt hw T _ _ x (hstrict x)
    simp only [support,Set.iUnion_subset_iff]
    intro E hE
    apply closure_minimal _ T.isClosed
    rw [Set.singleton_subset_iff]
    by_contra hout
    have hIso : IsoAt a.f (a.f E.val) := by_contra fun hn => hout (hlocus _ hn)
    let P : Prime X := ⟨_,codim_of_iso a E hIso⟩
    have hn : B P ≠ 0 := by
      intro hz
      exact Finsupp.mem_support_iff.mp hE (by
        simp [ht E P rfl,hH' P E rfl,hz,hzeroA P (.inr hz)])
    apply hout
    apply hT
    rw [hM]
    exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,subset_closure (Set.mem_singleton _)⟩
  refine ⟨W,a,L,G,⟨hw,hL,by simpa [G] using hc⟩,hl,hG,
    by simpa using hsnc 0,?_,?_,fun v hv => ⟨V,hzero _ v.normal _ _ hv,hi⟩,H,hH,?_,hsnc⟩
  · intro E
    obtain ⟨d,hd,hd'⟩ := h.1.2.2 W hw a E
    exact sub_nonneg.mp ((discrepancyUnique hX hw (he E) hd).symm ▸ hd')
  · intro E hE
    have hm := hzero W hw a E (by simpa [hE] using he E)
    let P : Prime X := ⟨_,codim_of_iso a E ⟨V,hm,hi⟩⟩
    exact ⟨P,(ht E P rfl).symm.trans hE,rfl⟩

  · intro E hE
    have hm := hzero W hw a E (by simpa [hE] using he E)
    let P : Prime X := ⟨_,codim_of_iso a E ⟨V,hm,hi⟩⟩
    exact (hH' P E rfl).trans (hzeroA P (.inl ((ht E P rfl).symm.trans hE)))

theorem resolve_dlt_pencil {p : ℕ} [CharP k p] (hp : p.Prime)
    {K B : Divisor X} (h : Dlt K B) (A : Divisor X) (ha : RCartier A)
    (hsupp : 0 ≤ A) (hfrac : A ≤ Fraction B) :
    ∃ (W : Variety k) (a : Modification W X) (L G : Divisor W), SubPair L G ∧
      PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧ (∀ x, SNCAt G x) ∧
      (∀ E, G E ≤ 1) ∧ (∀ E, G E = 1 → ∃ P, B P = 1 ∧ a.f E.val = P.val) ∧
      ∃ H, PullsTo a A H ∧ (∀ E, G E = 1 → H E = 0) ∧
        ∀ t : ℝ, ∀ x, SNCAt (G+t • H) x := by
  obtain ⟨W,a,L,G,hG,hL,hp',hs,hle,hunit,_,hH⟩ := resolve_dlt_pencil_iso hp h A ha hsupp hfrac
  exact ⟨W,a,L,G,hG,hL,hp',hs,hle,hunit,hH⟩

theorem resolve_dlt {p : ℕ} [CharP k p] (hp : p.Prime)
    {K B : Divisor X} (h : Dlt K B) :
    ∃ (W : Variety k) (a : Modification W X) (L G : Divisor W), SubPair L G ∧
      PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧ (∀ x, SNCAt G x) ∧
      (∀ E, G E ≤ 1) ∧ (∀ E, G E = 1 → a.f E.val ∈ FloorLocus B) := by
  have hfrac : 0 ≤ Fraction B := by
    intro P
    by_cases he : B P = 1
    · simp [Fraction,he]
    simpa [Fraction,he] using h.1.1 P
  obtain ⟨W,a,L,G,hg,hl,hG,hs,hb,hf,_⟩ :=
    resolve_dlt_pencil hp h 0 Session1.realZero le_rfl hfrac
  refine ⟨W,a,L,G,hg,hl,hG,hs,hb,fun E hE => ?_⟩
  obtain ⟨P,hP,hE⟩ := hf E hE
  rw [hE]
  exact Set.mem_iUnion₂.mpr ⟨P,hP,subset_closure (Set.mem_singleton _)⟩

omit [IsAlgClosed k] in
/-- A discrepancy below one at a nonexceptional place detects
a positive coefficient, so these extra valuations form a finite set. -/
private theorem low_finite {L H : Divisor W} (h : KltPair L H)
    (hfin : (Place.value '' {v | LowPlace L H v}).Finite) :
    (Place.value '' {v : Place W | ∃ d, LogDiscrepancy v.a L H v.E d ∧ d < 1}).Finite := by
  apply (hfin.union (H.support.finite_toSet.image (fun P => ord P))).subset
  rintro _ ⟨v,⟨d,hd,hlt⟩,rfl⟩
  by_cases hv : Exceptional v.a v.E
  · exact Or.inl ⟨v,⟨hv,d,hd,hlt.le⟩,rfl⟩
  let P : Prime W := ⟨_,not_not.mp hv⟩
  refine Or.inr ⟨P,Finsupp.mem_support_iff.mpr ?_,funext fun t =>
    (v.a.ord_pull h.1.1 v.normal v.E P rfl t).symm⟩
  obtain ⟨M,_,hm,hc⟩ := hd
  obtain ⟨D,hD,_,hp⟩ := pullbackExists h.1.1 v.normal v.a _ h.1.2.2
  have he := hc.unique (hD v.E) h.1.1
  rw [hm P v.E rfl,hp P v.E rfl,Finsupp.add_apply] at he
  linarith

/-- Raise the negative crepant coefficients to zero and drop all the
unit coefficients. At centres off the original floor the discrepancy
can only decrease under this replacement. -/
theorem low_on_dlt {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    {K B : Divisor X} (h : Dlt K B)
    (hcount : ∀ {Y : Variety k}, InRange p Y → ∀ L H : Divisor Y, KltPair L H →
      (Place.value '' {v | LowPlace L H v}).Finite) :
    (Place.value '' {v : Place X | v.center ∉ FloorLocus B ∧
      ∃ d, LogDiscrepancy v.a K B v.E d ∧ d < 1}).Finite := by
  obtain ⟨W,a,L,G,hLG,hL,hG,hs,hb,hfloor⟩ := resolve_dlt hp h
  have hw := hLG.1
  have hX := h.1.2.1
  have hc := Dilution.realCartierOnRegular hw (fun x => (hs x).1)
  let H := G.mapRange (fun t => if t = 1 then 0 else max t 0) (by simp)
  have he (P) : H P = if G P = 1 then 0 else max (G P) 0 := rfl
  have hH : SubPair L H := ⟨hw,hLG.2.1,hc _⟩
  have hk : KltPair L H := by
    refine ⟨hH,fun P => ?_,?_⟩
    · rw [Finsupp.zero_apply,he]
      split
      · exact le_rfl
      exact le_max_right _ _
    have hid : PullsTo (Modification.identity W) (L+H) (L+H) := by
      obtain ⟨D,hD,_,hp⟩ := pullbackExists hw hw (Modification.identity W) _ hH.2.2
      rwa [show D = L+H from Finsupp.ext fun P => hp P P rfl] at hD
    have hs' : ∀ x, SNCAt H x :=
      fun x => snc_of_subset H G (fun P hn hz => hn (by simp [he,hz])) x (hs x)
    apply (kltOnResolution _ _ hH _ hw L H hLG.2.1 (fun _ _ he => congrArg L (Subtype.ext he))
      hid hs').mpr
    intro P
    rw [he]
    split
    · exact zero_lt_one
    · exact max_lt ((hb P).lt_of_ne ‹_›) zero_lt_one
  have hfin := low_finite hk
    (hcount ⟨hr.1,(dimensionOfModification a).trans_lt hr.2⟩ L H hk)
  apply (hfin.image (fun f => f ∘ a.pull)).subset
  rintro _ ⟨v,⟨hout,d,hd,hlt⟩,rfl⟩
  obtain ⟨T,r,s,ht,hcomm⟩ := commonModel hX.1 a v.a
  obtain ⟨F,hF⟩ := (s.primeOver v.normal v.E).exists
  have hlog := (crepantDiscrepancy a r (composeModification s v.a) hcomm ht K B L G
    hX hLG hL hG F d).mpr (discrepancyOver hX hd s ht F hF)
  let w : Place W := ⟨T,ht,r,F⟩
  refine ⟨w.value,⟨w,?_,rfl⟩,?_⟩
  · let U : W.S.Opens := ⟨(support (G.filter (fun P => G P = 1)))ᶜ,
      (supportClosed _).isOpen_compl⟩
    have hU : r.f F.val ∈ U := by
      intro hh
      obtain ⟨P,hP,hsp⟩ := Set.mem_iUnion₂.mp hh
      have h1 : G P = 1 := by
        by_contra hn
        exact Finsupp.mem_support_iff.mp hP (by simp [hn])
      obtain ⟨Q,hQ,hQ'⟩ := Set.mem_iUnion₂.mp (hfloor P h1)
      have hsp' := (specializes_iff_mem_closure.mpr hsp).map a.f.continuous
      have hcen : a.f (r.f F.val) = v.center := by
        rw [← Scheme.Hom.comp_apply,hcomm,Scheme.Hom.comp_apply,hF]
        rfl
      rw [hcen] at hsp'
      exact hout (Set.mem_iUnion₂.mpr ⟨Q,hQ,
        ((specializes_iff_mem_closure.mpr hQ').trans hsp').mem_closure⟩)
    obtain ⟨D,hD,_⟩ := pullbackExists hw ht r (H-G) (hc _)
    have hz : 0 ≤ D F := by
      let E := G.filter (fun P => G P = 1)
      obtain ⟨R,hR,_⟩ := pullbackExists hw ht r E (hc _)
      have hz : R F = 0 := coeff_local_zero hw U hU (hR F) (fun P hP => by
        by_contra hn
        exact hP (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,
          subset_closure (Set.mem_singleton _)⟩))
      have hn : 0 ≤ H-G+(1:ℝ) • E := by
        intro P
        by_cases hP : G P = 1
        · simp [E,he,hP]
        simpa [E,he,hP] using show G P ≤ max (G P) 0 from le_max_left _ _
      simpa [hz] using ((hD F).add_smul (hR F) 1).nonneg hw hn
    obtain ⟨M,hm,hpush,hc'⟩ := hlog
    refine ⟨d-D F,⟨M,hm,hpush,?_⟩,(sub_le_self _ hz).trans_lt hlt⟩
    have hg := hc'.add_smul (hD F) 1
    rw [one_smul,add_assoc,add_sub_cancel,one_mul] at hg
    rw [show 1+M F-(d-D F) = 1+M F-d+D F by ring]
    exact hg
  · funext z
    change ord F (r.pull (a.pull z)) = ord v.E (v.a.pull z)
    rw [a.pull_comp r (composeModification s v.a) hcomm]
    exact s.ord_pull v.normal ht F v.E hF _

end BCHM.Directed
end
