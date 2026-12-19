module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirLow
public import BCHM.Session4.DirSafe
public import BCHM.Session4.ExRationalLC
public import BCHM.Types.Directed
import Mathlib.Tactic.Ring
import BCHM.Session4.NonLocus
import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import BCHM.Session4.DirSupport
import BCHM.Session2.DilutionRegular
public import BCHM.Session4.DirSNC
import BCHM.Session4.DirRestart
import BCHM.Session4.ExPullback
import BCHM.Session4.Strict
import BCHM.Session4.Perturb
import BCHM.Session4.DirAmple
import BCHM.Session5.Twists
import BCHM.Session5.MovContractions
import BCHM.Session5.Relative
import BCHM.Dilution
import Mathlib.Tactic.Abel
import BCHM.Session4.ExSNC
import StacksFrontier.RingTheory.RegularLocalRing.Basic
import BCHM.Applications
import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import BCHM.Session4.FibreDimensions
import BCHM.Session4.ExDimension
import BCHM.Session3.GStepsSupport
import BCHM.Adjunction
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import BCHM.Session1.Restriction
import BCHM.Session2.AdjunctionRelation
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Data.Nat.Find
import BCHM.Session2.ResolutionGraph
import BCHM.Session5.MovMulti

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4
variable {k : Type u} [Field k] {X Y W : Variety k}

variable [IsAlgClosed k]

/-- Resolve the ideal of a closed subset outside the dlt open, and choose
an exceptional polarization on the resulting log resolution. -/
private theorem resolve_centre {p : ℕ} [CharP k p] (hp : p.Prime)
    {K B : Divisor X} (h : Dlt K B) (x : X.S) (hunit : x ∈ FloorLocus B)
    (V : X.S.Opens) (hV : ∀ y ∈ V, SNCAt B y)
    (hzero : ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T),
      LogDiscrepancy a K B E 0 → a.f E.val ∈ V) (hout : x ∉ V) :
    ∃ (W : Variety k) (a : Modification W X) (L G F : Divisor W) (E : Prime W),
      SubPair L G ∧ PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧
      (∀ Q, G Q ≤ 1) ∧ 0 ≤ F ∧ Ample a.f (-F) ∧
      (∀ Q, G Q = 1 → F Q = 0) ∧ (∀ t : ℝ, ∀ y, SNCAt (G+t • F) y) ∧
      a.f E.val = x ∧ F E ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨support B,supportClosed B⟩
  have hnot : Z ≠ ⊤ := by
    intro he
    exact genericOutside B (show genericPoint X.S ∈ Z from by rw [he]; trivial)
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {x})
  have hI : (I.support : Set X.S) = closure {x} :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hunit
  have hsub : I.support ≤ Z := by
    change (I.support : Set X.S) ⊆ support B
    rw [hI]
    exact closure_minimal (Set.singleton_subset_iff.mpr
      (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr (hP.trans_ne one_ne_zero),hx⟩))
      (supportClosed B)
  have hne : I.support ≠ ⊤ := fun h => hnot (top_unique (h ▸ hsub))
  let M : Markings X :=
    ⟨{Z},by simpa using hnot,{I},by simpa using hne,∅,∅,by simp⟩
  have hM : M.closedUnion = Z := by simp [M,Markings.closedUnion,sup_eq_left.mpr hsub]
  have hX := h.1.2.1
  have hgood : M.GoodOn V := by
    refine ⟨fun y hy => ?_,?_,by simp [M],by simp [M]⟩
    · rw [hM]
      exact strict_of_snc hX.1 B y (hV y hy)
    intro J hJ y hy
    obtain rfl : J = I := Finset.mem_singleton.mp hJ
    obtain ⟨U,hu,hyU,hle⟩ := exists_isAffineOpen_mem_and_subset hy
    let A : X.S.affineOpens := ⟨U,hu⟩
    refine ⟨A,hyU,1,one_mem _,?_⟩
    rw [Ideal.span_singleton_one]
    apply top_unique
    rw [← Ideal.span_singleton_one]
    rw [Ideal.span_singleton_le_iff_mem]
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
    apply (PrimeSpectrum.mem_vanishingIdeal _ _).mpr
    intro z hz
    have hsp : x ⤳ A.property.fromSpec z := specializes_iff_mem_closure.mpr hz
    have hz' : A.property.fromSpec z ∈ A.val := by
      exact A.property.range_fromSpec.subset (Set.mem_range_self _)
    exact (hout (hsp.mem_open V.isOpen (hle hz'))).elim
  obtain ⟨W,a,hi,hw,_,_,hI',⟨T,hT,hlocus,hstrict⟩,F,hF,hFe,hFa,hFs⟩ :=
    simultaneousResolution hfrob hX.1 M V hgood
  obtain ⟨E,hE⟩ := prime_of_invertible a hw x I hI (hI' I (Finset.mem_singleton_self _))
  obtain ⟨L,⟨hL,hl⟩,_⟩ := canonicalLift a hX.1 hw K hX.2.1
  obtain ⟨J,hJ,hc,hj⟩ := pullbackExists hX.1 hw a _ hX.2.2
  let G := J-L
  have hG : PullsTo a (K+B) (L+G) := by simpa [G] using hJ
  have ht (E : Prime W) (P : Prime X) (he : a.f E.val = P.val) : G E = B P := by
    simp [G,hj P E he,hl P E he]
  have he (E : Prime W) : LogDiscrepancy a K B E (1-G E) :=
    ⟨L,hL,hl,by simpa only [Finsupp.add_apply,show 1+L E-(1-G E) = L E+G E by ring] using hG E⟩
  refine ⟨W,a,L,G,F,E,⟨hw,hL,by simpa [G] using hc⟩,hl,hG,?_,hFe,hFa,?_,?_,hE,?_⟩
  · intro Q
    obtain ⟨d,hd,hd'⟩ := h.1.2.2 W hw a Q
    exact sub_nonneg.mp ((discrepancyUnique hX hw (he Q) hd).symm ▸ hd')
  · intro Q hQ
    have hm := hzero W hw a Q (by simpa [hQ] using he Q)
    exact by_contra fun hn => (hFs Q).mp hn (codim_of_iso a Q ⟨V,hm,hi⟩)
  · intro t x
    apply sncAtOfStrictAt hw T _ _ x (hstrict x)
    simp only [support,Set.iUnion_subset_iff]
    intro E hE
    apply closure_minimal _ T.isClosed
    rw [Set.singleton_subset_iff]
    by_contra hout
    have hIso : IsoAt a.f (a.f E.val) := by_contra fun hn => hout (hlocus _ hn)
    let P : Prime X := ⟨_,codim_of_iso a E hIso⟩
    have hz : F E = 0 := by_contra fun hn => (hFs E).mp hn P.property
    have hn : B P ≠ 0 := fun hP => Finsupp.mem_support_iff.mp hE
      (by simp [ht E P rfl,hP,hz])
    apply hout
    apply hT
    rw [hM]
    exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,subset_closure rfl⟩
  · apply (hFs E).mpr
    intro he'
    have hsp := specializes_iff_mem_closure.mpr hx
    have hpq : x ≤ P.val := Scheme.le_iff_specializes.mpr hsp
    have heq : x = P.val := by
      refine ((Scheme.le_iff_specializes.mp ?_).antisymm hsp).eq
      by_contra hn
      have hlt := Order.coheight_strictAnti (lt_of_le_not_ge hpq hn)
        (show Order.coheight P.val < ⊤ by rw [P.property]; exact WithTop.coe_lt_top 1)
      rw [← hE,he',P.property] at hlt
      exact (lt_irrefl _ hlt)
    have hg : G E = 1 := (ht E P (hE.trans heq)).trans hP
    exact hout (hE ▸ hzero W hw a E (by simpa [hg] using he E))

end BCHM.Directed
end

/-! At a generic stratum the exceptional polarization of an SNC resolution
must vanish. Dilute its negative over the base, then descend the resulting
effective lc perturbation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {K B : Divisor X} {L D F : Divisor W} {p : ℕ} [InductionBound.{u} p] [CharP k p]

private theorem lower_sub_lc {B' : Divisor X} (h : SubLC K B) (hd : RCartier (K+B'))
    (hle : B' ≤ B) : SubLC K B' := by
  refine ⟨⟨h.1.1,h.1.2.1,hd⟩,?_⟩
  intro T ht a E
  obtain ⟨d,⟨J,hJ,hp,hc⟩,hn⟩ := h.2 T ht a E
  obtain ⟨M,hm,_⟩ := pullbackExists h.1.1 ht a _ (realSub h.1.2.2 hd)
  have hpos := (hm E).nonneg h.1.1 (sub_nonneg.mpr (add_le_add_right hle K))
  refine ⟨d+M E,⟨J,hJ,hp,?_⟩,add_nonneg hn hpos⟩
  have he := hc.add_smul (hm E) (-1)
  rw [neg_one_smul,← sub_eq_add_neg,sub_sub_cancel,neg_one_mul,← sub_eq_add_neg,sub_sub] at he
  exact he

private theorem polarized_boundary (hp : p.Prime) (a : Modification W X)
    (h : SubPair L D) (hb : ∀ E, D E ≤ 1) (hF : 0 ≤ F) (ha : Ample a.f (-F))
    (hz : ∀ E, D E = 1 → F E = 0) (hs : ∀ t : ℝ, ∀ x, SNCAt (D+t • F) x) :
    ∃ (J : Divisor W) (s : ℝ), 0 ≤ J ∧ 0 < s ∧ s • F ≤ J ∧
      RelLinEq a.f J 0 ∧ SubLC L (D+J) := by
  obtain ⟨t,ht,ht'⟩ := upperPerturbation D F
  let s := min t 1
  have hs' : 0 < s := lt_min ht zero_lt_one
  let R := (D+s • F).mapRange (fun d => max d 0) (by simp)
  have hr : ∀ x, SNCAt R x := by
    intro x
    refine snc_of_subset R (D+s • F) ?_ x (hs s x)
    intro P hP e
    apply hP
    change max ((D+s • F) P) 0 = 0
    rw [e,max_self]
  have hm (A : Divisor W) := Dilution.realCartierOnRegular h.1 (fun x => (hr x).1) A
  have hR : Dlt L R := by
    refine ⟨⟨fun P => (le_max_right ((D+s • F) P) 0),
      (sncSubLC L R ⟨h.1,h.2.1,hm _⟩ hr).mpr ?_⟩,⊤,fun x _ => hr x,by intros; trivial⟩
    intro E
    change max ((D+s • F) E) 0 ≤ 1
    refine max_le ?_ zero_le_one
    rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    rcases (hb E).eq_or_lt with he|he
    · simp [he,hz E he]
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left t 1) (hF E)) _) (ht' E he).le
  obtain ⟨H,hH,he,_,_,hpert⟩ := Dilution.dltPerturbation hp a.f a.projective L R _ hR
    (semiample_of_ample h.1 _ ha) 1 one_pos
  obtain ⟨hnew,_,_⟩ := hpert s hs'.le (by rw [Rat.cast_one]; exact min_le_right t 1)
  refine ⟨s • (F+H),s,smul_nonneg hs'.le (add_nonneg hF hH),hs',?_,?_,?_⟩
  · rw [smul_add]
    exact le_add_of_nonneg_right (smul_nonneg hs'.le hH)
  · exact (he.smul s).congrDiff (by rw [smul_add,smul_neg]; abel)
  apply lower_sub_lc hnew.1.2 (hm _)
  rw [smul_add,← add_assoc]
  exact add_le_add_left (show D+s • F ≤ R from fun P => le_max_left _ _) _

private theorem push_relative_zero (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) {J : Divisor W} (he : 0 ≤ J) (hr : RelLinEq a.f J 0) :
    ∃ H : Divisor X, 0 ≤ H ∧ PullsTo a H J := by
  let φ : BirationalContraction a.f :=
    ⟨X,hx,𝟙 _,(Modification.identity X).projective,W,hw,Modification.identity W,a,
      (Category.id_comp _).trans (Category.comp_id _).symm,fun E _ => E.property⟩
  obtain ⟨H,hH,_⟩ := transformUnique hw φ J
  obtain ⟨_,M,hM,hM'⟩ := Session5.transportRelation hw φ hr hH
    (show TransformsTo φ 0 0 from fun _ _ _ _ _ => rfl)
  rw [sub_zero] at hM hM'
  have hMJ : M = J := Finsupp.ext fun P => identityCoeff _ _ (hM P)
  exact ⟨H,transform_nonneg φ hH he,hMJ ▸ hM'⟩

theorem generic_mem (hp : p.Prime) (hd : InScope p X) (hf : QFactorial X)
    (h : Dlt K B) (x : X.S) (hs : Stratum B (closure {x}))
    (V : X.S.Opens) (hV : ∀ y ∈ V, SNCAt B y)
    (hzero : ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T),
      LogDiscrepancy a K B E 0 → a.f E.val ∈ V) : x ∈ V := by
  by_contra hbad
  have hx := h.1.2.1.1
  have hm : x ∈ FloorLocus B := by
    obtain ⟨J,⟨P,hP⟩,hu,_,hsub,_⟩ := hs
    exact Set.mem_iUnion₂.mpr ⟨P,hu P hP,hsub P hP (subset_closure rfl)⟩
  obtain ⟨W,a,L,G,F,E,hg,hl,hG,hb,hFe,ha,hz,hjoint,hE,hFE⟩ :=
    resolve_centre hp h x hm V hV hzero hbad
  have hw := hg.1
  obtain ⟨J,s,hJ,hs',hle,he,hLC⟩ := polarized_boundary hp a hg hb hFe ha hz hjoint
  obtain ⟨H,hH,hpull⟩ := push_relative_zero a hx hw hJ he
  have h' : LC K (B+H) := by
    refine ⟨add_nonneg h.1.1 hH,subLCDescends a hw _ _ _ _
      ⟨hx,h.1.2.1.2.1,realCartierOfFactorial hf _⟩ hl ?_ hLC⟩
    simpa only [one_smul,add_assoc] using pullbackLinear a _ _ _ _ hG hpull 1
  have hout := perturbation_real hp hd hf h hH h' hs
  have hn0 : J E = 0 := by
    let O : X.S.Opens := ⟨(support H)ᶜ,(supportClosed H).isOpen_compl⟩
    apply coeff_local_zero hx O (show a.f E.val ∈ O from by rw [hE]; exact hout) (hpull E)
    exact fun P hP => by_contra fun h => hP
      (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr h,subset_closure rfl⟩)
  have hpos : 0 < F E := lt_of_le_of_ne (hFe E) hFE.symm
  have he : s * F E ≤ J E := hle E
  exact (mul_pos hs' hpos).not_ge (he.trans_eq hn0)

theorem generic_snc (hp : p.Prime) (hd : InScope p X) (hf : QFactorial X)
    (h : Dlt K B) (x : X.S) (hs : Stratum B (closure {x})) : SNCAt B x := by
  obtain ⟨V,hV,hzero⟩ := h.2
  exact hV x (generic_mem hp hd hf h x hs V hV hzero)

end BCHM.Directed
end

/-! Local geometry of the strata of a strict normal crossing divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4
variable {k : Type u} [Field k] {X W : Variety k} {B : Divisor X}

private theorem coordinates_regular {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (t : Fin n → R) (hd : ringKrullDim R = n)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal R) (I : Finset (Fin n)) :
    IsRegularLocalRing (R ⧸ Ideal.span (t '' (I : Set (Fin n)))) ∧
    ringKrullDim (R ⧸ Ideal.span (t '' (I : Set (Fin n)))) + I.card = ringKrullDim R := by
  let J := Iᶜ
  let S := I.toList.map t
  let T := J.toList.map t
  have hs : S.length = I.card := by simp [S]
  have hst : (S ++ T).length = n := by
    simp [S,T,J,Finset.card_add_card_compl]
  have hgen : Ideal.ofList (S ++ T) = IsLocalRing.maximalIdeal R := by
    rw [Ideal.ofList,← ht]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq,List.mem_append,S,T,List.mem_map,Finset.mem_toList,
      J,Finset.mem_compl,Set.mem_range]
    constructor
    · rintro (⟨i,_,h⟩|⟨i,_,h⟩) <;> exact ⟨i,h⟩
    rintro ⟨i,rfl⟩
    by_cases hi : i ∈ I
    · exact .inl ⟨i,hi,rfl⟩
    exact .inr ⟨i,hi,rfl⟩
  have hm : (S ++ T).length = (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [hst]
    exact_mod_cast hd.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  have h := ((Stacks.RegularLocalRing.RegularSequence.solution R).1 _ hgen hm).2
    S.length (by simp)
  rw [List.take_left,hs] at h
  have hi : Ideal.ofList S = Ideal.span (t '' (I : Set (Fin n))) := by
    rw [Ideal.ofList]
    congr 1
    ext a
    simp [S]
  rwa [hi] at h


def germPrime {x y : X.S} (h : y ⤳ x) : PrimeSpectrum (X.S.presheaf.stalk x) :=
  Spec.map (X.S.presheaf.stalkSpecializes h) (IsLocalRing.closedPoint (X.S.presheaf.stalk y))

theorem image_germPrime {x y : X.S} (h : y ⤳ x) :
    X.S.fromSpecStalk x (germPrime h) = y := by
  erw [germPrime,← Scheme.Hom.comp_apply,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.fromSpecStalk_closedPoint]

private theorem order_germPrime {x y z : X.S} (hy : y ⤳ x) (hz : z ⤳ x) :
    (germPrime hy).asIdeal ≤ (germPrime hz).asIdeal ↔ y ⤳ z := by
  change germPrime hy ≤ germPrime hz ↔ _
  rw [PrimeSpectrum.le_iff_specializes]
  constructor
  · intro h
    simpa only [image_germPrime] using h.map (X.S.fromSpecStalk x).continuous
  · intro h
    apply (X.S.fromSpecStalk x).isEmbedding.isInducing.specializes_iff.mp
    change X.S.fromSpecStalk x (germPrime hy) ⤳ X.S.fromSpecStalk x (germPrime hz)
    simpa only [image_germPrime] using h

private theorem kernel_immersion (i : W.S ⟶ X.S) (x : W.S) :
    RingHom.ker (i.stalkMap x).hom =
      (germPrime ((genericPoint_specializes x).map i.continuous)).asIdeal := by
  ext a
  let y := genericPoint W.S
  let h := (genericPoint_specializes x).map i.continuous
  let b := X.S.presheaf.stalkSpecializes h a
  have he : i.stalkMap y b = algebraMap _ W.S.functionField (i.stalkMap x a) :=
    i.stalkSpecializes_stalkMap_apply y x (genericPoint_specializes x) a
  change i.stalkMap x a = 0 ↔ b ∈ IsLocalRing.maximalIdeal _
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,← isUnit_map_iff (i.stalkMap y).hom]
  change _ ↔ ¬ IsUnit (i.stalkMap y b)
  rw [he,isUnit_iff_ne_zero,not_not,map_eq_zero_iff _
    (IsFractionRing.injective (W.S.presheaf.stalk x) W.S.functionField)]

private theorem germEquation {x : X.S} (hx : IsNormal X.S)
    (P : Prime X) (hsp : P.val ⤳ x)
    (u : X.S.presheaf.stalk x) (hp : _root_.Prime u)
    (he : LocalEquation P.divisor x (algebraMap _ X.S.functionField u)) :
    (germPrime hsp).asIdeal = Ideal.span {u} := by
  let S := X.S.presheaf.stalk x
  change (IsLocalRing.maximalIdeal _).comap (X.S.presheaf.stalkSpecializes hsp).hom = _
  refine Ideal.eq_span_singleton_of_height_eq_one (heightOneIdeal P hsp) ?_ hp
  have := primeStalkDVR hx P
  let z := X.S.presheaf.stalkSpecializes hsp u
  have hz : z ≠ 0 := by
    intro hz
    have he := compatibleGerm P hsp u
    rw [show X.S.presheaf.stalkSpecializes hsp u = 0 from hz,map_zero] at he
    exact hp.ne_zero ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp he.symm)
  apply (Scheme.mem_maximalIdeal_iff_one_le_ord hz).mpr
  unfold z
  rw [compatibleGerm P hsp]
  obtain ⟨U,hu,_,he⟩ := he
  have ho := he P (hsp.mem_open U.isOpen hu)
  simp [Prime.divisor] at ho
  exact_mod_cast ho.le

private theorem coordinate_prime {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (t : Fin n → R) (hd : ringKrullDim R = n)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal R) (i : Fin n) :
    _root_.Prime (t i) := by
  let xs := List.ofFn t
  have hgen : Ideal.ofList xs = IsLocalRing.maximalIdeal R := by
    unfold Ideal.ofList
    rw [← ht]
    congr 1
    ext z
    simp [xs,List.mem_ofFn]
  have hlen : xs.length = (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [List.length_ofFn]
    exact_mod_cast hd.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  exact IsRegularLocalRing.prime_of_mem_of_ofList_eq_maximalIdeal hgen hlen
    (List.mem_ofFn.mpr ⟨i,rfl⟩)

private theorem omitted_coordinate {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (t : Fin n → R) (hd : ringKrullDim R = n)
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal R)
    (I : Finset (Fin n)) (k : Fin n) (h : t k ∈ Ideal.span (t '' (I : Set (Fin n)))) :
    k ∈ I := by
  by_contra hn
  let J := Finset.univ.erase k
  have hle : I ⊆ J := fun i hi => Finset.mem_erase.mpr
    ⟨fun he => hn (he ▸ hi),Finset.mem_univ _⟩
  have he : Ideal.span (t '' (J : Set (Fin n))) = IsLocalRing.maximalIdeal R := by
    rw [← ht]
    refine le_antisymm (Ideal.span_mono (Set.image_subset_range _ _)) (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    by_cases hi : i = k
    · subst i
      exact Ideal.span_mono (Set.image_mono (show (I : Set (Fin n)) ⊆ J from hle)) h
    exact Ideal.subset_span ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,rfl⟩
  have hfin : (IsLocalRing.maximalIdeal R).spanFinrank ≤ J.card := by
    rw [← he]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (J.finite_toSet.image t)).trans
      ((Set.ncard_image_le (f := t) J.finite_toSet).trans (by simp))
  have hdim : ringKrullDim R ≤ J.card :=
    (ringKrullDim_le_spanFinrank_maximalIdeal _).trans (by exact_mod_cast hfin)
  rw [hd] at hdim
  have hl : J.card < n := by
    simpa [J] using Finset.card_erase_lt_of_mem (Finset.mem_univ k)
  exact hl.not_ge (by exact_mod_cast hdim)

private theorem germRegularAux {x y : X.S} (hx : IsNormal X.S) (hs : SNCAt B x)
    (hy : y ⤳ x) (hz : Stratum B (closure {y})) :
    IsRegularLocalRing ((X.S.presheaf.stalk x) ⧸ (germPrime hy).asIdeal) ∧
    (∃ J : Finset (Prime X), (∀ R ∈ J, B R = 1 ∧ x ∈ R.locus) ∧
      ∀ w : X.S, w ⤳ x → (∀ R ∈ J, w ∈ R.locus) → y ⤳ w) ∧
    ∀ (P : Prime X), B P = 1 → ∀ h : x ∈ P.locus,
    ((germPrime hy).asIdeal ⊔ (germPrime (show P.val ⤳ x from
      specializes_iff_mem_closure.mpr h)).asIdeal).IsPrime ∧
    ∀ (A : Prime X), B A = 1 → y ∉ A.locus → ∀ hA : x ∈ A.locus,
      (germPrime (show A.val ⤳ x from specializes_iff_mem_closure.mpr hA)).asIdeal ≤
      (germPrime hy).asIdeal ⊔ (germPrime (show P.val ⤳ x from
        specializes_iff_mem_closure.mpr h)).asIdeal → A = P := by
  obtain ⟨J,_,hu,_,hJ,hmax⟩ := hz
  obtain ⟨hr,n,t,hd,ht,i,hi,he⟩ := hs
  have := hr
  have hsp (P : J) : P.val.val ⤳ x :=
    specializes_iff_mem_closure.mpr (hJ _ P.property hy.mem_closure)
  let c (P : J) : {E : Prime X // B E ≠ 0 ∧ x ∈ E.locus} :=
    ⟨P.val,(hu _ P.property).trans_ne one_ne_zero,(hsp P).mem_closure⟩
  let j (P : J) := i (c P)
  let I := Finset.univ.image j
  let q := Ideal.span (t '' (I : Set (Fin n)))
  have hreg : IsRegularLocalRing ((X.S.presheaf.stalk x) ⧸ q) :=
    (coordinates_regular t hd ht I).1
  let Q : PrimeSpectrum (X.S.presheaf.stalk x) :=
    ⟨q,(Ideal.Quotient.isDomain_iff_prime q).mp (IsRegularLocalRing.isDomain _)⟩
  let z := X.S.fromSpecStalk x Q
  have heq (P : J) : (germPrime (hsp P)).asIdeal = Ideal.span {t (j P)} :=
    germEquation hx _ _ _ (coordinate_prime t hd ht _) (he (c P))
  have hz (P : J) : z ∈ P.val.locus := by
    have le : germPrime (hsp P) ≤ Q := by
      change (germPrime (hsp P)).asIdeal ≤ q
      rw [heq,Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨_,Finset.mem_image.mpr ⟨P,Finset.mem_univ _,rfl⟩,rfl⟩
    have h := ((PrimeSpectrum.le_iff_specializes _ _).mp le).map
      (X.S.fromSpecStalk x).continuous
    rw [image_germPrime] at h
    exact h.mem_closure
  have hq : Q ≤ germPrime hy := by
    change q ≤ (germPrime hy).asIdeal
    apply Ideal.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp hl
    have h' := (order_germPrime (hsp P) hy).mpr
      (specializes_iff_mem_closure.mpr (hJ _ P.property (subset_closure rfl)))
    rwa [heq,Ideal.span_singleton_le_iff_mem] at h'
  have hzy := ((PrimeSpectrum.le_iff_specializes _ _).mp hq).map (X.S.fromSpecStalk x).continuous
  rw [image_germPrime] at hzy
  have hsub : closure {z} ⊆ closure {y} :=
    hmax _ isIrreducible_singleton.closure (fun P hP =>
      closure_minimal (Set.singleton_subset_iff.mpr (hz ⟨P,hP⟩)) isClosed_closure)
      (closure_minimal (Set.singleton_subset_iff.mpr hzy.mem_closure) isClosed_closure)
  have hze : z = y := (hzy.antisymm
    (specializes_iff_mem_closure.mpr (hsub (subset_closure rfl)))).eq
  have hQ : Q = germPrime hy := (X.S.fromSpecStalk x).isEmbedding.injective
    (hze.trans (image_germPrime hy).symm)
  rw [← hQ]
  refine ⟨hreg,⟨J,fun R hR => ⟨hu R hR,hJ R hR hy.mem_closure⟩,?_⟩,fun P hP hxP => ?_⟩
  · intro w hw hW
    apply (order_germPrime hy hw).mp
    rw [← hQ]
    change q ≤ (germPrime hw).asIdeal
    apply Ideal.span_le.mpr
    rintro _ ⟨l,hl,rfl⟩
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp hl
    have hh := (order_germPrime (hsp P) hw).mpr
      (specializes_iff_mem_closure.mpr (hW _ P.property))
    rwa [heq,Ideal.span_singleton_le_iff_mem] at hh
  let e : {E : Prime X // B E ≠ 0 ∧ x ∈ E.locus} :=
    ⟨P,hP.trans_ne one_ne_zero,hxP⟩
  have heP := germEquation hx P (specializes_iff_mem_closure.mpr hxP)
    (t (i e)) (coordinate_prime t hd ht _) (he e)
  rw [heP,sup_comm]
  constructor
  · change (Ideal.span {t (i e)} ⊔ q).IsPrime
    have hr' := (coordinates_regular t hd ht (insert (i e) I)).1
    have hh : (Ideal.span (t '' (↑(insert (i e) I) : Set (Fin n)))).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime _).mp (IsRegularLocalRing.isDomain _)
    rwa [Finset.coe_insert,Set.image_insert_eq,Ideal.span_insert] at hh
  intro A hA hmiss hxA hle
  let a : {E : Prime X // B E ≠ 0 ∧ x ∈ E.locus} :=
    ⟨A,hA.trans_ne one_ne_zero,hxA⟩
  have heA := germEquation hx A (specializes_iff_mem_closure.mpr hxA)
    (t (i a)) (coordinate_prime t hd ht _) (he a)
  have hm : i a ∈ insert (i e) I := by
    apply omitted_coordinate t hd ht
    rw [Finset.coe_insert,Set.image_insert_eq,Ideal.span_insert]
    rwa [heA,Ideal.span_singleton_le_iff_mem] at hle
  rcases Finset.mem_insert.mp hm with he'|hm
  · exact congrArg Subtype.val (hi he')
  obtain ⟨R,_,hR⟩ := Finset.mem_image.mp hm
  have hRA : R.val = A := congrArg Subtype.val (hi hR)
  exact (hmiss (hJ A (hRA ▸ R.property) (subset_closure rfl))).elim

/-- At an SNC point a fixed component of an intersection of unit divisors
is the unique germ cut out by the corresponding coordinate equations. -/
theorem coordinates_stratum {x y : X.S} (hx : IsNormal X.S)
    (hs : SNCAt B x) (hy : y ⤳ x) (hz : Stratum B (closure {y})) :
    ∃ J : Finset (Prime X), (∀ R ∈ J, B R = 1 ∧ x ∈ R.locus) ∧
      ∀ w : X.S, w ⤳ x → (∀ R ∈ J, w ∈ R.locus) → y ⤳ w :=
  (germRegularAux hx hs hy hz).2.1

theorem regular_stratum (hx : IsNormal X.S) (i : W.S ⟶ X.S) [IsClosedImmersion i]
    (hZ : Stratum B (Set.range i)) (x : W.S) (hs : SNCAt B (i x)) :
    IsRegularLocalRing (W.S.presheaf.stalk x) := by
  have hz : Stratum B (closure {i (genericPoint W.S)}) := by
    have he : closure {i (genericPoint W.S)} = Set.range i := by
      refine Set.Subset.antisymm (closure_minimal (Set.singleton_subset_iff.mpr
        (Set.mem_range_self _)) i.isClosedEmbedding.isClosed_range) ?_
      rintro _ ⟨y,rfl⟩
      exact ((genericPoint_specializes y).map i.continuous).mem_closure
    exact he.symm ▸ hZ
  have hreg : IsRegularLocalRing
      ((X.S.presheaf.stalk (i x)) ⧸ RingHom.ker (i.stalkMap x).hom) := by
    rw [kernel_immersion]
    exact (germRegularAux hx hs _ hz).1
  exact IsRegularLocalRing.of_ringEquiv
    (RingHom.quotientKerEquivOfSurjective (f := (i.stalkMap x).hom) (i.stalkMap_surjective _))


theorem cut_irreducible (hx : IsNormal X.S) (f : W.S ⟶ X.S)
    (hz : Stratum B (closure {f (genericPoint W.S)})) (x : W.S)
    (hf : Function.Surjective (f.stalkMap x).hom) (hs : SNCAt B (f x))
    (P : Prime X) (hP : B P = 1) (hmiss : f (genericPoint W.S) ∉ P.locus)
    (hm : f x ∈ P.locus) :
    ∃ a : X.S.presheaf.stalk (f x), LocalEquation P.divisor (f x) (algebraMap _ X.S.functionField a) ∧
      Irreducible (f.stalkMap x a) := by
  have hy := (genericPoint_specializes x).map f.continuous
  have hp := ((germRegularAux hx hs hy hz).2.2 P hP hm).1
  obtain ⟨hr,n,t,hd,ht,i,hi,he⟩ := hs
  let e : {E : Prime X // B E ≠ 0 ∧ f x ∈ E.locus} :=
    ⟨P,hP.trans_ne one_ne_zero,hm⟩
  let u := t (i e)
  have heP := germEquation hx P (specializes_iff_mem_closure.mpr hm)
    u (coordinate_prime t hd ht _) (he e)
  rw [heP,← kernel_immersion] at hp
  have hh := Ideal.map_isPrime_of_surjective hf (le_sup_left :
    RingHom.ker (f.stalkMap x).hom ≤ RingHom.ker (f.stalkMap x).hom ⊔ Ideal.span {u})
  rw [Ideal.map_sup,RingHom.map_ker,bot_sup_eq,Ideal.map_span,Set.image_singleton] at hh
  have hn : (f.stalkMap x).hom u ≠ 0 := by
    intro h
    apply hmiss
    apply Specializes.mem_closure
    apply (order_germPrime (specializes_iff_mem_closure.mpr hm) hy).mp
    rw [heP,← kernel_immersion,Ideal.span_singleton_le_iff_mem]
    exact h
  exact ⟨u,he e,((Ideal.span_singleton_prime hn).mp hh).irreducible⟩


theorem least_cut {x y : X.S} (hx : IsNormal X.S) (hs : SNCAt B x)
    (hy : y ⤳ x) (hz : Stratum B (closure {y})) (P : Prime X)
    (hP : B P = 1) (h : x ∈ P.locus) :
    ∃ z : X.S, y ⤳ z ∧ z ∈ P.locus ∧ z ⤳ x ∧
      (∀ w : X.S, y ⤳ w → w ∈ P.locus → w ⤳ x → z ⤳ w) ∧
      ∀ Q : Prime X, B Q = 1 → y ∉ Q.locus → z ∈ Q.locus → Q = P := by
  have hxP := specializes_iff_mem_closure.mpr h
  obtain ⟨hq,hu⟩ := (germRegularAux hx hs hy hz).2.2 P hP h
  let Q : PrimeSpectrum (X.S.presheaf.stalk x) := ⟨_,hq⟩
  let z := X.S.fromSpecStalk x Q
  have h1 : germPrime hy ≤ Q := by
    change (germPrime hy).asIdeal ≤ Q.asIdeal
    exact le_sup_left
  have h2 : germPrime hxP ≤ Q := by
    change (germPrime hxP).asIdeal ≤ Q.asIdeal
    exact le_sup_right
  have hz1 := ((PrimeSpectrum.le_iff_specializes _ _).mp h1).map (X.S.fromSpecStalk x).continuous
  have hz2 := ((PrimeSpectrum.le_iff_specializes _ _).mp h2).map (X.S.fromSpecStalk x).continuous
  rw [image_germPrime] at hz1 hz2
  have hall (w : X.S) (hw : y ⤳ w) (hw' : w ∈ P.locus) (hsp : w ⤳ x) : z ⤳ w := by
    have hQ : Q ≤ germPrime hsp := by
      change Q.asIdeal ≤ (germPrime hsp).asIdeal
      exact sup_le ((order_germPrime hy hsp).mpr hw)
        ((order_germPrime hxP hsp).mpr (specializes_iff_mem_closure.mpr hw'))
    have h' := ((PrimeSpectrum.le_iff_specializes _ _).mp hQ).map (X.S.fromSpecStalk x).continuous
    rwa [image_germPrime] at h'
  have hzx := hall x hy h (specializes_refl _)
  refine ⟨z,hz1,hz2.mem_closure,hzx,hall,fun A hA hm ha => ?_⟩
  have hsp := specializes_iff_mem_closure.mpr ha
  have he : Q = germPrime hzx := (X.S.fromSpecStalk x).isEmbedding.injective
    (image_germPrime hzx).symm
  apply hu A hA hm (hsp.trans hzx).mem_closure
  change _ ≤ Q.asIdeal
  rw [he]
  exact (order_germPrime _ hzx).mpr hsp

end BCHM.Directed
end

/-! Generic points of components and transport under a modification over
its isomorphism locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
variable {k : Type u} [Field k] {X W : Variety k} {B : Divisor X}

theorem stratum_point {x : X.S} : Stratum B (closure {x}) ↔
    ∃ J : Finset (Prime X), J.Nonempty ∧ (∀ P ∈ J, B P = 1 ∧ x ∈ P.locus) ∧
      ∀ y : X.S, y ⤳ x → (∀ P ∈ J, y ∈ P.locus) → y = x := by
  constructor
  · rintro ⟨J,hJ,hU,_,hL,hmax⟩
    refine ⟨J,hJ,fun P hP => ⟨hU P hP,hL P hP (subset_closure rfl)⟩,fun y h hy => ?_⟩
    have hsub : closure {y} ⊆ closure {x} := hmax _ isIrreducible_singleton.closure
      (fun P hP => closure_minimal (Set.singleton_subset_iff.mpr (hy P hP)) isClosed_closure)
      (closure_minimal (Set.singleton_subset_iff.mpr h.mem_closure) isClosed_closure)
    exact (h.antisymm (specializes_iff_mem_closure.mpr (hsub (subset_closure rfl)))).eq
  rintro ⟨J,hJ,hU,hmax⟩
  refine ⟨J,hJ,fun P hP => (hU P hP).1,isIrreducible_singleton.closure,
    fun P hP => closure_minimal (Set.singleton_subset_iff.mpr (hU P hP).2) isClosed_closure,
    fun T ht hT hs => ?_⟩
  have htx : ht.genericPoint ⤳ x := ht.isGenericPoint_genericPoint_closure.specializes
    (subset_closure (hs (subset_closure rfl)))
  have he := hmax _ htx (fun P hP =>
    closure_minimal (hT P hP) isClosed_closure ht.isGenericPoint_genericPoint_closure.mem)
  rw [← he,ht.genericPoint_closure_eq]
  exact subset_closure

theorem generization_in {x : X.S} (Z : Set X.S) (hZ : IsClosed Z) (hx : x ∈ Z) :
    ∃ y ∈ Z, y ⤳ x ∧ ∀ z ∈ Z, z ⤳ y → z = y := by
  have : QuasiSober Z := hZ.isClosedEmbedding_subtypeVal.quasiSober
  let C : irreducibleComponents Z :=
    ⟨irreducibleComponent ⟨x,hx⟩,irreducibleComponent_mem_irreducibleComponents _⟩
  let y := (genericPoints.ofComponent C).val
  have hy : IsGenericPoint y C.val := genericPoints.isGenericPoint_ofComponent C
  refine ⟨y.val,y.property,(hy.specializes mem_irreducibleComponent).map continuous_subtypeVal,
    fun z hz hzy => ?_⟩
  let w : Z := ⟨z,hz⟩
  have hw : w ⤳ y := (subtype_specializes_iff _ _).mpr hzy
  have hs : C.val ⊆ closure {w} := fun t ht => (hw.trans (hy.specializes ht)).mem_closure
  have he : w ∈ C.val := C.property.2 isIrreducible_singleton.closure hs (subset_closure rfl)
  exact congrArg Subtype.val (hw.antisymm (hy.specializes he)).eq

theorem image_closure {Y : Variety k} (f : X.S ⟶ Y.S) (hc : IsClosedMap f)
    (x : X.S) : f '' closure {x} = closure {f x} := by
  refine Set.Subset.antisymm ?_ (closure_minimal
    (Set.singleton_subset_iff.mpr ⟨_,subset_closure rfl,rfl⟩) (hc _ isClosed_closure))
  rintro _ ⟨z,hz,rfl⟩
  exact ((specializes_iff_mem_closure.mpr hz).map f.continuous).mem_closure

theorem iso_gen (a : Modification W X) {x y : W.S} (hi : IsoAt a.f (a.f x))
    (hy : y ⤳ x) : IsoAt a.f (a.f y) := by
  obtain ⟨V,hV,h⟩ := hi
  exact ⟨V,(hy.map a.f.continuous).mem_open V.isOpen hV,h⟩

theorem specializes_of_iso (a : Modification W X) {x y : W.S}
    (hi : IsoAt a.f (a.f x)) (h : a.f y ⤳ a.f x) : y ⤳ x := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  obtain ⟨z,hz,he⟩ := (image_closure _ a.f.isClosedMap y).symm.subset h.mem_closure
  exact (iso_injective a hi he).symm ▸ specializes_iff_mem_closure.mpr hz

theorem stratum_iso (a : Modification W X) (hx : IsNormal X.S) (hs : Small a)
    {G : Divisor W} (hp : PushesTo a G B)
    (x : W.S) (hi : IsoAt a.f (a.f x)) :
    Stratum G (closure {x}) ↔ Stratum B (closure {a.f x}) := by
  rw [stratum_point,stratum_point]
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  let d (E : Prime W) : Prime X := ⟨_,hs E⟩
  choose u hu using fun P => (a.primeOver hx P).exists
  constructor
  · rintro ⟨J,hJ,hE,hmax⟩
    refine ⟨J.image d,hJ.image _,?_,fun y hy hY => ?_⟩
    · intro P hP
      obtain ⟨E,hEJ,rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨he,hxE⟩ := hE E hEJ
      exact ⟨(hp _ E rfl).symm.trans he,
        ((specializes_iff_mem_closure.mpr hxE).map a.f.continuous).mem_closure⟩
    obtain ⟨z,rfl⟩ := Resolution.surjective a y
    have hzx := specializes_of_iso a hi hy
    have he : z = x := hmax z hzx (fun E hEJ =>
      (specializes_of_iso a (iso_gen a hi hzx) (specializes_iff_mem_closure.mpr
        (hY _ (Finset.mem_image_of_mem d hEJ)))).mem_closure)
    exact congrArg a.f he
  · rintro ⟨J,hJ,hP,hmax⟩
    refine ⟨J.image u,hJ.image _,?_,fun y hy hY => ?_⟩
    · intro E hE
      obtain ⟨P,hPJ,rfl⟩ := Finset.mem_image.mp hE
      have h := specializes_iff_mem_closure.mpr (hP P hPJ).2
      rw [← hu P] at h
      exact ⟨(hp _ _ (hu P)).trans (hP P hPJ).1,(specializes_of_iso a hi h).mem_closure⟩
    apply (iso_injective a hi ?_).symm
    apply hmax _ (hy.map a.f.continuous)
    intro P hPJ
    have h := (specializes_iff_mem_closure.mpr (hY _ (Finset.mem_image_of_mem u hPJ))).map
      a.f.continuous
    rw [hu] at h
    exact h.mem_closure

end BCHM.Directed
end

/-! Induction for a supplementary unit divisor on a dlt stratum.
The argument uses the generic point of the given component throughout,
without needing a transversality assumption at the point of intersection. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1 Strata
variable {k : Type u} [Field k] {X W : Variety k} {B K : Divisor X}
    {G L : Divisor W} {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem finite_regular_iso (a : Modification W X) (ha : AlgebraicGeometry.IsFinite a.f)
    (y : W.S) (hr : IsRegularLocalRing (X.S.presheaf.stalk (a.f y))) : IsoAt a.f (a.f y) := by
  obtain ⟨U,_,hu⟩ := Applications.regularLocus X
  have hy := (hu _).mpr hr
  have : Nonempty U.toScheme := ⟨⟨_,hy⟩⟩
  have : Nonempty (a.f ⁻¹ᵁ U).toScheme := ⟨⟨y,hy⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  have := isIntegral_of_isOpenImmersion (a.f ⁻¹ᵁ U).ι
  have : IsNormal U.toScheme := by
    apply (isNormal_iff_stalk_normal _).mpr
    intro z
    have : IsRegularLocalRing (X.S.presheaf.stalk (U.ι z)) := (hu z.val).mp z.property
    have := IsRegularLocalRing.of_ringEquiv (asIso (U.ι.stalkMap z)).commRingCatIsoToRingEquiv
    exact ⟨IsRegularLocalRing.isDomain _,isIntegrallyClosed_of_isRegularLocalRing _⟩
  have : AlgebraicGeometry.IsFinite (a.f ∣_ U) := inferInstance
  exact ⟨U,hy,isIso_of_isIntegralHom_of_isBirational_of_isNormal _ (a.birational.morphismRestrict U)⟩

theorem unit_locus (B : Divisor X) (Q : Prime X) (hQ : B Q = 1) : Stratum B Q.locus := by
  refine ⟨{Q},Finset.singleton_nonempty Q,by simpa using hQ,
    isIrreducible_singleton.closure,?_,fun _ _ h _ => h Q (Finset.mem_singleton_self _)⟩
  simp

theorem lift_specialization {Y : Variety k} (g : W.S ⟶ Y.S) (hc : IsClosedMap g)
    (y : W.S) {z : Y.S} (h : g y ⤳ z) : ∃ t, y ⤳ t ∧ g t = z := by
  obtain ⟨t,ht,he⟩ := (image_closure g hc y).symm.subset h.mem_closure
  exact ⟨t,specializes_iff_mem_closure.mpr ht,he⟩

variable [IsAlgClosed k]

theorem small_stratum (hp : p.Prime) (hr : InScope p W)
    (a : Modification W X) (hs : Small a) (h : Dlt K B)
    (hf : QFactorial W) (hg : Dlt L G) (hl : PushesTo a L K)
    (hG : PushesTo a G B) (hD : PullsTo a (K+B) (L+G))
    (w : W.S) (hw : Stratum G (closure {w})) :
    Stratum B (closure {a.f w}) := by
  have hx := h.1.2.1.1
  have ht := hg.1.2.1.1
  obtain ⟨V,hV,hzero⟩ := h.2
  have hi (x : W.S) (hx' : a.f x ∈ V) : IsoAt a.f (a.f x) :=
    smallIsoAt a ht hx hs _ (.inr (hV _ hx').1)
  have hv := generic_mem hp hr hf hg w hw (a.f ⁻¹ᵁ V)
    (fun x hx' => snc_up a hx hG x (hi x hx') (hV _ hx')) (by
      intro T hn b E he
      apply hzero T hn (composeModification b a) E
      exact (crepantDiscrepancy a b _ rfl hn K B L G h.1.2.1 hg.1.2.1 hl hD E 0).mp he)
  exact (stratum_iso a hx hs hG w (hi w hv)).mp hw

private theorem normalized_dim {Q : Prime X} (N : Normalization Q.locus) :
    topologicalKrullDim X.S = topologicalKrullDim N.T.S + 1 := by
  have := N.closed
  have he : topologicalKrullDim N.V.S = topologicalKrullDim (closure {Q.val}) :=
    (N.i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr N.image)).isHomeomorph.topologicalKrullDim_eq
  rw [dimensionOfModification N.a,he,dimensionAt X Q.val,Q.property,WithBot.coe_one]

theorem supplementary_unit (hp : p.Prime) (n : ℕ) :
    ∀ {X : Variety k} {K B : Divisor X}, topologicalKrullDim X.S = n →
    InScope p X → QFactorial X → Dlt K B →
    ∀ (P : Prime X) (z x : X.S), B P = 1 → Stratum B (closure {z}) →
      z ∉ P.locus → z ⤳ x → x ∈ P.locus →
      (∀ y : X.S, z ⤳ y → y ∈ P.locus → y ⤳ x → y = x) →
      Stratum B (closure {x}) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X K B hdim hr hf h P z x hP hstr hmiss hzx hxP hmax
    have hx := h.1.2.1.1
    obtain ⟨Q,hQ,hzQ⟩ : ∃ Q : Prime X, B Q = 1 ∧ z ∈ Q.locus := by
      obtain ⟨J,⟨Q,hQ⟩,hu,_⟩ := stratum_point.mp hstr
      exact ⟨Q,hu _ hQ⟩
    obtain ⟨N,hN,hNdim⟩ := normalize Q hr
    have := N.closed
    have := N.finite
    have : AlgebraicGeometry.IsFinite N.map := by unfold Normalization.map; infer_instance
    have hn := N.map.isClosedMap
    let C := B-Q.divisor
    let A : PrimeNormalization Q :=
      ⟨N.V,N.T,N.i,N.closed,N.base,N.image,N.a,N.finite,N.normal⟩
    have hC : C Q = 0 := by simp [C,Prime.divisor,hQ]
    have heq : Q.divisor+C = B := by unfold C; abel
    have h' : Dlt K (Q.divisor+C) := heq.symm ▸ h
    obtain ⟨J,G,hG,hg⟩ := lcAdjunction hp hr.inRange K C h'.1 hC A
    obtain ⟨hg',_,hstrata,hfloor⟩ := dltAdjunction hp hr.inRange K C h' hC hf A J G hG
    rw [heq] at hstrata
    obtain ⟨z',hz'⟩ := hN.symm.subset hzQ
    obtain ⟨x',hzx',hx'⟩ := lift_specialization N.map hn z' (show N.map z' ⤳ x by rwa [hz'])
    have hskip : ¬ Q.locus ⊆ P.locus := fun h => hmiss (h hzQ)
    have hpq : Q ≠ P := fun he => hskip (by rw [he])
    have hcP : C P = 1 := by simp [C,Prime.divisor,hP,hpq]
    obtain ⟨D,hD,_,hpos,hsupp⟩ := cut_support hf hx N P hskip
    have hcover (v : N.T.S) (hv : N.map v ∈ P.locus)
        (hs : Stratum G (closure {v})) (hzv : z ⤳ N.map v) (hvx : v ⤳ x') :
        Stratum B (closure {x}) := by
      have he : N.map v = x := hmax _ hzv
        hv (by simpa only [hx'] using hvx.map N.map.continuous)
      have h' := ((hstrata _).mp hs).1
      change Stratum B (N.map '' closure {v}) at h'
      rwa [image_closure _ hn,he] at h'
    by_cases hu : closure {z} = Q.locus
    · have hxD : x' ∈ support D := by rw [hsupp]; exact show N.map x' ∈ P.locus by rwa [hx']
      obtain ⟨R,hR,hxR⟩ := Set.mem_iUnion₂.mp hxD
      have hv := hsupp.subset (Graphs.support_of_coeff (Finsupp.mem_support_iff.mp hR))
      have hrG : G R = 1 := (in_floor R).mp
        (hfloor.symm.subset (Set.mem_iUnion₂.mpr ⟨P,hcP,hv⟩))
      exact hcover _ hv (unit_locus G R hrG) (specializes_iff_mem_closure.mpr
        (hu.symm.subset (hN.subset (Set.mem_range_self _)))) (specializes_iff_mem_closure.mpr hxR)
    have hS : Stratum G (closure {z'}) := by
      apply (hstrata _).mpr
      change Stratum B (N.map '' closure {z'}) ∧ N.map '' closure {z'} ⊂ Q.locus
      rw [image_closure _ hn,hz']
      exact ⟨hstr,ssubset_of_subset_of_ne
        (closure_minimal (Set.singleton_subset_iff.mpr hzQ) isClosed_closure) hu⟩
    obtain ⟨D',hD',hDp,hDf⟩ := weighted_floor hf hx N hC (G := G) hfloor
    obtain ⟨T,a,L,F,hs,hfac,hf',hl,hpull⟩ := weighted_small hp hNdim hg' hD' hDp hDf
    have := isProper_of_isProjectiveMorphism _ a.projective.1
    have ht := hf'.1.2.1.1
    have hpush : PushesTo a F G := by
      intro P Q he
      have hh := NV.pullPush a N.normal hpull P Q he
      rw [Finsupp.add_apply,Finsupp.add_apply,hl P Q he] at hh
      exact add_left_cancel hh
    have hreg : IsRegularLocalRing (N.V.S.presheaf.stalk (N.a.f z')) :=
      regular_stratum hx N.i (by rw [N.image]; exact unit_locus B Q hQ) _
        (show SNCAt B (N.map z') by rw [hz']; exact generic_snc hp hr hf h z hstr)
    have := iso_stalk N.a z' (finite_regular_iso N.a N.finite _ hreg)
    have hreg' := IsRegularLocalRing.of_ringEquiv (asIso (N.a.f.stalkMap z')).commRingCatIsoToRingEquiv
    have hi := smallIsoAt a ht N.normal hs z' (.inr hreg')
    obtain ⟨u,hu⟩ := Resolution.surjective a z'
    have hus : Stratum F (closure {u}) := (stratum_iso a N.normal hs hpush u
      (by rwa [hu])).mpr (by rwa [hu])
    obtain ⟨y,huy,hy⟩ := lift_specialization a.f a.f.isClosedMap u (show a.f u ⤳ x' by rwa [hu])
    obtain ⟨V,hv,_,_⟩ := pullbackExists N.normal ht a _ (realOfQ hD)
    have hh : support V = a.f ⁻¹' (N.map ⁻¹' P.locus) := by
      rw [Graphs.pull_support_eq N.normal ht hD hpos hv,hsupp]
    have hyV : y ∈ support V := hh.symm.subset (show N.map (a.f y) ∈ P.locus by rwa [hy,hx'])
    obtain ⟨R,hR,hyR⟩ := Set.mem_iUnion₂.mp hyV
    have hRD : R.locus ⊆ support V := Set.subset_iUnion₂_of_subset R hR (Set.Subset.refl _)
    have hRn : u ∉ R.locus := fun h' => hmiss (by
      rw [← hz',← hu]; exact hh.subset (hRD h'))
    let S : Prime N.T := ⟨_,hs R⟩
    have hS' : G S = 1 := (in_floor S).mp
      (hfloor.symm.subset (Set.mem_iUnion₂.mpr ⟨P,hcP,hh.subset (hRD (subset_closure rfl))⟩))
    have hRF : F R = 1 := (hpush S R rfl).trans hS'
    obtain ⟨w,⟨huw,hwR⟩,hwy,hm⟩ := generization_in (closure {u} ∩ R.locus)
      (isClosed_closure.inter isClosed_closure) ⟨huy.mem_closure,hyR⟩
    obtain ⟨m,hm'⟩ := dimensionNatural T
    have he : topologicalKrullDim X.S = topologicalKrullDim T.S + 1 := by
      rw [dimensionOfModification a]; exact normalized_dim N
    rw [hdim,hm'] at he
    have hmn : m < n := by
      have hh : n = m+1 := by exact_mod_cast he
      omega
    have ht' : InScope p T := ⟨hr.1,by rw [dimensionOfModification a]; exact hNdim.2⟩
    have hspec := specializes_iff_mem_closure.mpr huw
    have hwS := ih m hmn hm' ht' hfac hf' R u w hRF hus hRn hspec hwR
      (fun t ht hr' => hm t ⟨ht.mem_closure,hr'⟩)
    exact hcover _ (hh.subset (hRD hwR)) (small_stratum hp ht' a hs hg' hfac hf' hl hpush hpull w hwS)
      (by simpa only [hu,hz'] using (hspec.map a.f.continuous).map N.map.continuous) (by simpa only [hy] using hwy.map a.f.continuous)

end BCHM.Directed
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1 Strata
variable {k : Type u} [Field k] {X W : Variety k} {B K : Divisor X}
    {G L : Divisor W} {p : ℕ} [InductionBound.{u} p] [CharP k p]

private theorem proper_cut_order (hx : IsNormal X.S) (hn : IsNormal W.S)
    (f : W.S ⟶ X.S) (P : Prime X) (hD : ProperRestriction f P.divisor G)
    (Q : Prime W) (u : X.S.presheaf.stalk (f Q.val))
    (hu : LocalEquation P.divisor (f Q.val) (algebraMap _ X.S.functionField u))
    (hir : Irreducible (f.stalkMap Q.val u)) : G Q = 1 := by
  obtain ⟨r,c,A,hA,hM,hf⟩ := hD
  obtain ⟨a,b,h,hb⟩ := hf Q
  let v := algebraMap _ W.S.functionField (f.stalkMap Q.val u)
  have := primeStalkDVR hn Q
  have hv : v ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hir.ne_zero
  obtain ⟨V,hV,hu,he⟩ := hu
  have hh := Adjunction.compareOrder (f := f) hx c (fun _ : Fin 1 => (1 : ℝ)) Q a b
    (fun _ => algebraMap _ X.S.functionField u) (fun _ => v)
    (fun i => by obtain ⟨_,_,h',_⟩ := (h i).1; exact ⟨h',(h i).2⟩)
    (fun _ => ⟨hu,restrict_germ _ _ _,hv⟩) (by
      intro R hR
      have e := congrArg (fun D : Divisor X => D R) hM
      simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul] at e
      rw [Fin.sum_univ_one,one_mul,← he R (hR.mem_open V.isOpen hV),e]
      exact Finset.sum_congr rfl fun i _ => by
        obtain ⟨U,hU,_,hU'⟩ := (h i).1
        rw [hU' R (hR.mem_open U.isOpen hU)])
  have ho : ord Q v = 1 := Scheme.ord_algebraMap_irreducible hir
  rwa [Fin.sum_univ_one,one_mul,ho,Int.cast_one,← hb] at hh

theorem finite_cut_maximal {Z : Set X.S} (N : Normalization Z)
    (P : Prime X) (hm : ¬ Z ⊆ P.locus) (Q : Prime N.T)
    (y : X.S) (hy : N.map (genericPoint N.T.S) ⤳ y)
    (hP : y ∈ P.locus) (h : y ⤳ N.map Q.val) : y = N.map Q.val := by
  have := N.finite
  have := N.closed
  have hc := imageCodim N.a.projective 0 (by simp [dimensionOfModification N.a])
    (fun y => by simpa using topologicalKrullDim_zero_of_discreteTopology (N.a.f.fiber y)) Q
  obtain ⟨t,rfl⟩ : y ∈ Set.range N.i :=
    hy.mem_closed N.i.isClosedEmbedding.isClosed_range (Set.mem_range_self _)
  have ht : t ⤳ N.a.f Q.val := by
    apply specializes_iff_mem_closure.mpr
    rw [N.i.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image]
    simpa only [Set.mem_preimage,Set.image_singleton,Normalization.map,Scheme.Hom.comp_apply] using h.mem_closure
  have hle := Scheme.le_iff_specializes.mpr ht
  by_cases he : t = N.a.f Q.val
  · exact congrArg N.i he
  have hlt' : N.a.f Q.val < t := lt_of_le_not_ge hle fun h' =>
    he (ht.antisymm (Scheme.le_iff_specializes.mp h')).eq
  have hlt := Order.coheight_strictAnti hlt' ((Order.coheight_anti hle).trans_lt
    (hc.trans_lt (WithTop.coe_lt_top 1)))
  have hz : Order.coheight t = 0 := by
    by_contra he
    exact (hlt.trans_le hc).not_ge (Order.one_le_iff_pos.mpr (pos_of_ne_zero he))
  exfalso
  apply hm
  rw [← N.image]
  rintro _ ⟨v,rfl⟩
  have hspec := Scheme.le_iff_specializes.mp ((Order.coheight_eq_zero.mp hz)
    (Scheme.le_iff_specializes.mpr (genericPoint_specializes t)))
  exact ((hspec.trans (genericPoint_specializes v)).map N.i.continuous).mem_closed
    isClosed_closure hP

/-- Arbitrary characteristic. Only the generic points of the proper cut
need SNC charts. -/
theorem unitCuts_snc [IsAlgClosed k]
    (hf : QFactorial X) (K B : Divisor X)
    (hd : Dlt K B) (Z : Set X.S) (hz : Stratum B Z) (N : Normalization Z)
    (P : Prime X) (hP : B P = 1) (hm : ¬ Z ⊆ P.locus)
    (hsnc : ∀ E : Prime N.T, N.map E.val ∈ P.locus → SNCAt B (N.map E.val)) :
    ∃ D : Divisor N.T, QCartier D ∧ Restricts N.map P.divisor D ∧
      support D = N.map ⁻¹' P.locus ∧
      ∀ E ∈ D.support, D E = 1 ∧ Stratum B (N.map '' E.locus) := by
  have hx := hd.1.2.1.1
  obtain ⟨D,hD,hR,_,hs,hpr⟩ := cut_proper hf hx N P hm
  have := N.closed
  have := N.finite
  have : AlgebraicGeometry.IsFinite N.map := by unfold Normalization.map; infer_instance
  have hn := N.map.isClosedMap
  have he : closure {N.map (genericPoint N.T.S)} = Z := by
    rw [← image_closure _ hn,(genericPoint_spec _).def,Set.image_univ]
    change Set.range (N.a.f ≫ N.i) = Z
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
      (Resolution.surjective N.a),Set.image_univ,N.image]
  have hmiss : N.map (genericPoint N.T.S) ∉ P.locus := by
    intro h
    exact hm (he ▸ closure_minimal (Set.singleton_subset_iff.mpr h) isClosed_closure)
  have hz' : Stratum B (closure {N.map (genericPoint N.T.S)}) := by rwa [he]
  refine ⟨D,hD,hR,hs,fun E hE => ?_⟩
  have hv : N.map E.val ∈ P.locus :=
    hs.subset (Set.mem_iUnion₂.mpr ⟨E,hE,subset_closure rfl⟩)
  have hsnc := hsnc E hv
  have hS : Stratum B (closure {N.map E.val}) := by
    have hy := (genericPoint_specializes E.val).map N.map.continuous
    obtain ⟨J,hJ,hW⟩ := coordinates_stratum hx hsnc hy hz'
    refine stratum_point.mpr ⟨insert P J,Finset.insert_nonempty _ _,?_,?_⟩
    · intro R hR
      rcases Finset.mem_insert.mp hR with rfl|h
      · exact ⟨hP,hv⟩
      exact hJ R h
    intro w hw hw'
    exact finite_cut_maximal N P hm E w (hW w hw (fun _ h => hw' _ (Finset.mem_insert_of_mem h)))
      (hw' _ (Finset.mem_insert_self _ _)) hw
  have hreg := regular_stratum hx N.i (by rw [N.image]; exact hz) (N.a.f E.val) hsnc
  have hi := iso_stalk N.a E.val (finite_regular_iso N.a N.finite _ hreg)
  have hsurj : Function.Surjective (N.map.stalkMap E.val).hom := by
    change Function.Surjective (N.map.stalkMap E.val)
    rw [Normalization.map,Scheme.Hom.stalkMap_comp]
    exact (ConcreteCategory.bijective_of_isIso (N.a.f.stalkMap E.val)).2.comp
      (N.i.stalkMap_surjective _)
  obtain ⟨u,hu,hu'⟩ := cut_irreducible hx N.map hz' E.val hsurj hsnc P hP hmiss hv
  exact ⟨proper_cut_order hx N.normal N.map P hpr E u hu hu',by
    rw [Prime.locus,image_closure _ hn]; exact hS⟩

theorem unitCuts_range [IsAlgClosed k] (hp : p.Prime) (hr : InScope p X)
    (hf : QFactorial X) (K B : Divisor X)
    (hd : Dlt K B) (Z : Set X.S) (hz : Stratum B Z) (N : Normalization Z)
    (P : Prime X) (hP : B P = 1) (hm : ¬ Z ⊆ P.locus) :
    ∃ D : Divisor N.T, QCartier D ∧ Restricts N.map P.divisor D ∧
      support D = N.map ⁻¹' P.locus ∧
      ∀ E ∈ D.support, D E = 1 ∧ Stratum B (N.map '' E.locus) := by
  apply unitCuts_snc hf K B hd Z hz N P hP hm
  intro E hv
  obtain ⟨n,hdim⟩ := dimensionNatural X
  have := N.closed
  have := N.finite
  have : AlgebraicGeometry.IsFinite N.map := by unfold Normalization.map; infer_instance
  have he : closure {N.map (genericPoint N.T.S)} = Z := by
    rw [← image_closure _ N.map.isClosedMap,(genericPoint_spec _).def,Set.image_univ]
    change Set.range (N.a.f ≫ N.i) = Z
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
      (Resolution.surjective N.a),Set.image_univ,N.image]
  have hmiss : N.map (genericPoint N.T.S) ∉ P.locus := by
    intro h
    exact hm (he ▸ closure_minimal (Set.singleton_subset_iff.mpr h) isClosed_closure)
  have hz' : Stratum B (closure {N.map (genericPoint N.T.S)}) := by rwa [he]
  have hS := supplementary_unit hp n hdim hr hf hd P _ _ hP hz' hmiss
    ((genericPoint_specializes E.val).map N.map.continuous) hv (finite_cut_maximal N P hm E)
  exact generic_snc hp hr hf hd _ hS

end BCHM.Directed
end

/-! Select one immediate superstratum, without using a codimension
purity theorem for intersections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1 Strata
variable {k : Type u} [Field k] {X W : Variety k} {B K : Divisor X}

theorem depth_bound {d : ℕ} (hd : topologicalKrullDim X.S = d) (x : X.S) :
    (Order.coheight x).toNat ≤ d ∧ ((Order.coheight x).toNat : ℕ∞) = Order.coheight x := by
  have hle : Order.coheight x ≤ d := by
    have hh : Order.krullDim X.S ≤ (d : WithBot ℕ∞) := by
      rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.S))]
      exact hd.le
    exact WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim _).trans hh)
  have he := ENat.natCast_toNat (ne_of_lt (hle.trans_lt (WithTop.coe_lt_top d)))
  exact ⟨by exact_mod_cast he.trans_le hle,he⟩

theorem proper_depth {x y : X.S} (h : closure {x} ⊂ closure {y}) :
    (Order.coheight y).toNat < (Order.coheight x).toNat := by
  obtain ⟨d,hd⟩ := dimensionNatural X
  have hle : x ≤ y := Scheme.le_iff_specializes.mpr <| specializes_iff_mem_closure.mpr
    (h.1 (subset_closure rfl))
  have hxy : x < y := lt_of_le_not_ge hle fun h' => h.2 <| closure_minimal
    (Set.singleton_subset_iff.mpr (Scheme.le_iff_specializes.mp h').mem_closure)
    isClosed_closure
  have hx := (depth_bound hd x).2
  have hy := (depth_bound hd y).2
  have hlt := Order.coheight_strictAnti hxy (by rw [← hy]; exact WithTop.coe_lt_top _)
  rw [← hy,← hx] at hlt
  exact_mod_cast hlt

theorem generic_stratum {Z : Set X.S} (hz : Stratum B Z) :
    ∃ z : X.S, Z = closure {z} := by
  obtain ⟨J,_,_,hi,hh,hm⟩ := hz
  have hc := hm _ hi.closure (fun P hP => closure_minimal (hh _ hP)
    isClosed_closure) subset_closure
  exact ⟨hi.genericPoint, (Set.Subset.antisymm subset_closure hc).trans
    hi.genericPoint_closure_eq.symm⟩

theorem immediate_parent {z : X.S} (hz : Stratum B (closure {z})) :
    (∃ P : Prime X, B P = 1 ∧ z = P.val) ∨
    ∃ y : X.S, Stratum B (closure {y}) ∧ closure {z} ⊂ closure {y} ∧
      ∀ x : X.S, Stratum B (closure {x}) → closure {z} ⊆ closure {x} →
        closure {x} ⊂ closure {y} → closure {x} = closure {z} := by
  by_cases h : ∃ P : Prime X, B P = 1 ∧ z = P.val
  · exact Or.inl h
  obtain ⟨J,⟨P,hP⟩,hu,_⟩ := stratum_point.mp hz
  obtain ⟨hp,hzP⟩ := hu _ hP
  have hzp : closure {z} ⊂ closure {P.val} := by
    refine ⟨closure_minimal (Set.singleton_subset_iff.mpr hzP) isClosed_closure,fun h' => ?_⟩
    exact h ⟨P,hp,((specializes_iff_mem_closure.mpr (h' (subset_closure rfl))).antisymm
      (specializes_iff_mem_closure.mpr hzP)).eq⟩
  let C (n : ℕ) := ∃ y : X.S, Stratum B (closure {y}) ∧ closure {z} ⊂ closure {y} ∧
    (Order.coheight y).toNat = n
  have h0 : C (Order.coheight P.val).toNat := ⟨_,unit_locus B P hp,hzp,rfl⟩
  obtain ⟨y,hy,hzy,he⟩ := Nat.findGreatest_spec (proper_depth hzp).le h0
  refine Or.inr ⟨y,hy,hzy,fun x hx hzx hxy => ?_⟩
  by_contra hn
  have hl := proper_depth hxy
  rw [he] at hl
  have h' := ssubset_of_subset_of_ne hzx (Ne.symm hn)
  exact Nat.findGreatest_is_greatest hl (proper_depth h').le ⟨x,hx,h',rfl⟩

end BCHM.Directed
end

/-! It suffices in any characteristic to establish the SNC condition at
the generic points of strata. At such points the number of distinct
units equals the local dimension, so a codimension-one cut on the
normalization cannot be a proper specialization of another stratum. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Directed
open Session1 Session4 Strata
variable {k : Type u} [Field k] {X : Variety k} {K B : Divisor X} {Z : Set X.S}

private theorem units_at_generic (hx : IsNormal X.S) (z : X.S) (h : Stratum B (closure {z}))
    (hs : SNCAt B z) :
    ∃ I : Finset (Prime X), (∀ R ∈ I, B R = 1 ∧ z ∈ R.locus) ∧
      Order.coheight z ≤ I.card := by
  obtain ⟨I,hI,hmax⟩ := coordinates_stratum hx hs (specializes_refl z) h
  refine ⟨I,hI,?_⟩
  obtain ⟨hr,n,t,hd,ht,i,hi,he⟩ := hs
  have := hr
  let c (P : I) : {E : Prime X // B E ≠ 0 ∧ z ∈ E.locus} :=
    ⟨P.val,(hI _ P.property).1.trans_ne one_ne_zero,(hI _ P.property).2⟩
  let j (P : I) := i (c P)
  let J := Finset.univ.image j
  let q := Ideal.span (t '' (J : Set (Fin n)))
  have hreg : IsRegularLocalRing ((X.S.presheaf.stalk z) ⧸ q) :=
    (coordinates_regular t hd ht J).1
  let Q : PrimeSpectrum (X.S.presheaf.stalk z) :=
    ⟨q,(Ideal.Quotient.isDomain_iff_prime q).mp (IsRegularLocalRing.isDomain _)⟩
  let w := X.S.fromSpecStalk z Q
  have hw : w ⤳ z := by
    have : Q.asIdeal.IsPrime := Q.isPrime
    have hs' : Q ≤ IsLocalRing.closedPoint (X.S.presheaf.stalk z) :=
      IsLocalRing.le_maximalIdeal_of_isPrime Q.asIdeal
    have hw' := ((PrimeSpectrum.le_iff_specializes _ _).mp hs').map
      (X.S.fromSpecStalk z).continuous
    rwa [Scheme.fromSpecStalk_closedPoint] at hw'
  have hwz : z ⤳ w := by
    apply hmax w hw
    intro P hP
    have hsp := specializes_iff_mem_closure.mpr (hI P hP).2
    have le : germPrime hsp ≤ Q := by
      change (germPrime hsp).asIdeal ≤ q
      rw [germEquation hx _ hsp _ (coordinate_prime t hd ht _) (he (c ⟨P,hP⟩)),
        Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨_,Finset.mem_image.mpr ⟨⟨P,hP⟩,Finset.mem_univ _,rfl⟩,rfl⟩
    have h' := ((PrimeSpectrum.le_iff_specializes _ _).mp le).map
      (X.S.fromSpecStalk z).continuous
    rw [image_germPrime] at h'
    exact h'.mem_closure
  have hQ : Q = IsLocalRing.closedPoint (X.S.presheaf.stalk z) := by
    apply (X.S.fromSpecStalk z).isEmbedding.injective
    rw [Scheme.fromSpecStalk_closedPoint]
    exact (hw.antisymm hwz).eq
  have hp : q = IsLocalRing.maximalIdeal (X.S.presheaf.stalk z) := congrArg PrimeSpectrum.asIdeal hQ
  have hfull : J = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro l
    apply omitted_coordinate t hd ht
    change t l ∈ q
    rw [hp,← ht]
    exact Ideal.subset_span (Set.mem_range_self _)
  have hle : n ≤ I.card := by
    have hh := Finset.card_image_le (s := Finset.univ) (f := j)
    change J.card ≤ _ at hh
    simpa [hfull] using hh
  rw [ringKrullDim_stalk_eq_coheight] at hd
  exact (show Order.coheight z = n by exact_mod_cast hd).trans_le (by exact_mod_cast hle)

theorem units_bound {x : X.S} (hs : SNCAt B x) (I : Finset (Prime X))
    (hI : ∀ P ∈ I, B P = 1 ∧ x ∈ P.locus) : (I.card : ℕ∞) ≤ Order.coheight x := by
  obtain ⟨_,n,t,hd,_,i,hi,_⟩ := hs
  let c (P : I) : {E : Prime X // B E ≠ 0 ∧ x ∈ E.locus} :=
    ⟨P.val,(hI _ P.property).1.trans_ne one_ne_zero,(hI _ P.property).2⟩
  have hc : Function.Injective c := fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have hh : I.card ≤ n := by simpa using Fintype.card_le_of_injective _ (hi.comp hc)
  rw [ringKrullDim_stalk_eq_coheight] at hd
  exact (show (I.card : ℕ∞) ≤ n by exact_mod_cast hh).trans_eq (by exact_mod_cast hd.symm)

variable [IsAlgClosed k]

private theorem normalized_prime_bound (N : Normalization Z) (z : X.S) (hz : closure {z} = Z)
    (E : Prime N.T) : Order.coheight (N.map E.val) ≤ 1 + Order.coheight z := by
  have := N.closed
  have := N.finite
  have : AlgebraicGeometry.IsFinite N.map := by unfold Normalization.map; infer_instance
  have hp : ProjectiveOver N.map :=
    ⟨Resolution.finiteProjective _,by rw [Normalization.map,Category.assoc,N.base,N.a.projective.2]⟩
  have hdim : topologicalKrullDim N.T.S = topologicalKrullDim (closure {z}) := by
    rw [dimensionOfModification N.a]
    exact (N.i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (N.image.trans hz.symm))).isHomeomorph.topologicalKrullDim_eq
  let x := N.map E.val
  obtain ⟨U,j,_,hj,hj'⟩ := NV.pointClosure x
  obtain ⟨m,hm⟩ := dimensionNatural U
  have he : topologicalKrullDim (closure {x}) = (m : WithBot ℕ∞) :=
    (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hj')).isHomeomorph.topologicalKrullDim_eq.symm.trans hm
  have hCl : topologicalKrullDim (closure {E.val}) ≤ topologicalKrullDim (closure {x}) := by
    simpa only [Nat.cast_zero,zero_add] using dimClosure hp 0
      (fun y => by simpa using topologicalKrullDim_zero_of_discreteTopology (N.map.fiber y)) E.val
  have hh : (m : WithBot ℕ∞) + (Order.coheight x : WithBot ℕ∞) ≤
      (m : WithBot ℕ∞) + 1 + (Order.coheight z : WithBot ℕ∞) := by
    rw [← he,← dimensionAt X x,dimensionAt X z,← hdim,dimensionAt N.T E.val,E.property,WithBot.coe_one]
    exact add_le_add (add_le_add hCl le_rfl) le_rfl
  have hh' : (m : ℕ∞) + Order.coheight x ≤ (m : ℕ∞) + 1 + Order.coheight z := by
    exact_mod_cast hh
  rw [add_assoc] at hh'
  exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top _)).mp hh'

theorem unitCuts_of_generic_snc (hf : QFactorial X) (K B : Divisor X)
    (hd : Dlt K B) (Z : Set X.S) (hz : Stratum B Z) (N : Normalization Z)
    (P : Prime X) (hP : B P = 1) (hm : ¬ Z ⊆ P.locus)
    (hsnc : ∀ x : X.S, Stratum B (closure {x}) → SNCAt B x) :
    ∃ D : Divisor N.T, QCartier D ∧ Restricts N.map P.divisor D ∧
      support D = N.map ⁻¹' P.locus ∧
      ∀ E ∈ D.support, D E = 1 ∧ Stratum B (N.map '' E.locus) := by
  apply unitCuts_snc hf K B hd Z hz N P hP hm
  intro E hE
  obtain ⟨z,rfl⟩ := generic_stratum hz
  obtain ⟨I,hI,hcard⟩ := units_at_generic hd.1.2.1.1 z hz (hsnc z hz)
  have hnew : P ∉ I := fun h => hm (closure_minimal
    (Set.singleton_subset_iff.mpr (hI P h).2) isClosed_closure)
  let J := insert P I
  have hin : N.map E.val ∈ closure {z} := N.image.subset (Set.mem_range_self _)
  have hx (R : Prime X) (hR : R ∈ J) : B R = 1 ∧ N.map E.val ∈ R.locus := by
    rcases Finset.mem_insert.mp hR with rfl|hR'
    · exact ⟨hP,hE⟩
    exact ⟨(hI R hR').1,closure_minimal (Set.singleton_subset_iff.mpr (hI R hR').2)
      isClosed_closure hin⟩
  obtain ⟨y,hy,hyx,hmax⟩ := generization_in (⋂ R ∈ J,R.locus)
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure)
    (x := N.map E.val) (Set.mem_iInter₂.mpr fun R hR => (hx _ hR).2)
  have hu (R : Prime X) (hR : R ∈ J) : B R = 1 ∧ y ∈ R.locus :=
    ⟨(hx R hR).1,Set.mem_iInter₂.mp hy R hR⟩
  have hs : SNCAt B y := hsnc y (stratum_point.mpr ⟨J,Finset.insert_nonempty _ _,hu,
    fun t ht ht' => hmax t (Set.mem_iInter₂.mpr ht') ht⟩)
  suffices N.map E.val = y by rw [this]; exact hs
  by_contra hne
  have hlt : N.map E.val < y := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hyx)
    (fun h => hne ((Scheme.le_iff_specializes.mp h).antisymm hyx).eq)
  have hbound : Order.coheight (N.map E.val) ≤ J.card := by
    rw [show J.card = I.card+1 from Finset.card_insert_of_notMem hnew,Nat.cast_add,Nat.cast_one,add_comm]
    exact (normalized_prime_bound N z rfl E).trans (add_le_add le_rfl hcard)
  have hlt' := Order.coheight_strictAnti hlt
    ((Order.coheight_anti hlt.le).trans_lt (hbound.trans_lt (WithTop.coe_lt_top _)))
  exact hlt'.not_ge (hbound.trans (units_bound hs J hu))

end BCHM.Directed
end
