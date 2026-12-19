module
public import BCHM.Session2.AdjunctionTransport
public import BCHM.Session2.AdjunctionNormal
public import BCHM.Session2.AdjunctionCrossing
public import BCHM.Session2.AdjunctionTopology
public import BCHM.Session2.AdjunctionConnected
import BCHM.Session2.ResolutionLocus
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-! At a crossing of the branch with the marking the different has the
coefficient of that marking. In codimension two any intersection of two
unit components is the centre of discrepancy zero. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
open Comparison
variable {k : Type u} [Field k] {X Y W : Variety k} {P : Prime X} {n p : ℕ}

theorem crossingUnique (a : Modification W Y) (ha : AlgebraicGeometry.IsFinite a.f)
    (i : Y.S ⟶ X.S) (hi : IsClosedImmersion i) (him : Set.range i = P.locus)
    (ν : Normalization P W) (hν : ν.ι = a.f ≫ i)
    (y : W.S) {B : Divisor X} (hB : B P = 0) (hs : SNCAt (P.divisor+B) (ν.ι y))
    (R : Prime X) (hr : B R ≠ 0) (Q T : Prime W)
    (hQ : ν.ι Q.val ∈ R.locus) (hT : ν.ι T.val ∈ R.locus)
    (hq : y ∈ Q.locus) (ht : y ∈ T.locus) : Q = T := by
  have hQ' := specializes_iff_mem_closure.mpr hq
  have hT' := specializes_iff_mem_closure.mpr ht
  obtain ⟨_,_,_,_,_,_,h⟩ := crossingChart a ha i hi him ν hν y hB hs
  obtain ⟨_,_,_,h⟩ := h ⟨R,hr,(hQ'.map ν.ι.continuous).mem_closed isClosed_closure hQ⟩
  obtain ⟨U,hu,_,he⟩ := h Q hQ' hQ
  obtain ⟨V,hv,_,he'⟩ := h T hT' hT
  have heq := he Q (hQ'.mem_open U.isOpen hu)
  rw [← he' Q (hQ'.mem_open V.isOpen hv)] at heq
  by_contra hn
  simp [Prime.divisor,Ne.symm hn] at heq

private theorem justBranch {B : Divisor X} {x : X.S}
    (hb : B P = 0) (hs : SNCAt (P.divisor+B) x) : SNCAt P.divisor x := by
  obtain ⟨hr,d,t,hd,ht,j,hj,he⟩ := hs
  let f (R : Nearby P.divisor x) : Nearby (P.divisor+B) x :=
    ⟨R.val,by
      have hr : P = R.val := by
        by_contra h
        exact R.property.1 (by simp [Prime.divisor,h])
      simp [← hr,Prime.divisor,hb],R.property.2⟩
  have hinj : Function.Injective f := fun R T h =>
    Subtype.ext (show R.val = T.val from congrArg (fun z : Nearby (P.divisor+B) x => z.val) h)
  exact ⟨hr,d,t,hd,ht,j ∘ f,hj.comp hinj,fun R => he (f R)⟩

private theorem coeffOn [PerfectField k] (hx : IsNormal X.S) (ν : Normalization P W)
    (F : Frame X (n+1)) (G : Frame W n) (hres : Residue ν F G) (Q : Prime W)
    (hv : Function.Surjective (ν.ι.stalkMap Q.val))
    {B : Divisor X} {Θ : Divisor W} (hb : B P = 0)
    (hs : SNCAt (P.divisor+B) (ν.ι Q.val))
    (h : LocalRestriction ν (ν.ι Q.val) (F.K+P.divisor+B) (G.K+Θ))
    (c : ℝ) (u : X.F) (v : W.F) (hu : u ≠ 0) (hr : RestrictsFunction ν.ι u v)
    (hv' : v ≠ 0) (he : ∀ R : Prime X, R.val ⤳ ν.ι Q.val → B R = c * (ord R u : ℝ)) :
    Θ Q = c * (ord Q v : ℝ) := by
  obtain ⟨a,b,⟨U,hU,ha,hA⟩,hab,⟨V,hV,hb',hB⟩⟩ :=
    smoothResidue ν hx F G hres Q.val hv (justBranch hb hs)
  obtain ⟨r,d,t,s,ht,hx',hw'⟩ := h
  have h₀ : ∀ i : Fin 2, (![a,u] i) ≠ 0 ∧ RestrictsFunction ν.ι (![a,u] i) (![b,v] i) ∧
      (![b,v] i) ≠ 0 := by
    intro i
    fin_cases i
    · exact ⟨ha,hab,hb'⟩
    · exact ⟨hu,hr,hv'⟩
  have h' := compareOrder hx d ![(1:ℝ),c] Q t s ![a,u] ![b,v] ht h₀ (fun R hR => by
    rw [← hx' R hR,Finsupp.add_apply,hA R (hR.mem_open U.isOpen hU),he R hR]
    simp [Fin.sum_univ_two])
  rw [← hw' Q rfl,Finsupp.add_apply,hB Q hV] at h'
  simpa [Fin.sum_univ_two] using h'

theorem crossingValues [PerfectField k] (a : Modification W Y) (ha : AlgebraicGeometry.IsFinite a.f)
    (i : Y.S ⟶ X.S) (hi : IsClosedImmersion i) (him : Set.range i = P.locus)
    (ν : Normalization P W) (hν : ν.ι = a.f ≫ i) (hx : IsNormal X.S)
    (F : Frame X (n+1)) (G : Frame W n) (hres : Residue ν F G) (Q : Prime W)
    {B : Divisor X} {Θ : Divisor W} (hb : B P = 0)
    (hs : SNCAt (P.divisor+B) (ν.ι Q.val))
    (h : LocalRestriction ν (ν.ι Q.val) (F.K+P.divisor+B) (G.K+Θ)) :
    (Θ Q ≠ 0 → ν.ι Q.val ∈ support B) ∧
      ∀ R : Prime X, B R ≠ 0 → ν.ι Q.val ∈ R.locus → Θ Q = B R := by
  have hv : Function.Surjective (ν.ι.stalkMap Q.val) := by
    rw [hν] at hs ⊢
    exact surjectiveOnCrossing a ha i hi him _ (by simp [Prime.divisor,hb]) hs
  obtain ⟨hc,hp⟩ := codimensionOfPrime ν F G Q
  constructor
  · intro hn
    by_contra hno
    apply hn
    have h₀ := coeffOn hx ν F G hres Q hv hb hs h 0 1 1 one_ne_zero
      ⟨1,map_one _,map_one (ν.ι.stalkMap _).hom⟩ one_ne_zero (fun R hR => by
        rw [zero_mul]
        by_contra h'
        exact hno (Set.mem_iUnion₂.mpr
          ⟨R,Finsupp.mem_support_iff.mpr h',specializes_iff_mem_closure.mp hR⟩))
    simpa using h₀
  intro R hr hr'
  obtain ⟨_,_,_,_,_,_,hchart⟩ := crossingChart a ha i hi him ν hν Q.val hb hs
  obtain ⟨u,⟨U,hU,hu,hU'⟩,hr₀,h'⟩ := hchart ⟨R,hr,hr'⟩
  obtain ⟨V,hV,hv',hV'⟩ := h' Q (specializes_refl _) hr'
  have h₀ := coeffOn hx ν F G hres Q hv hb hs h (B R) u _ hu hr₀ hv' (fun T hT => by
    rw [← hU' T (hT.mem_open U.isOpen hU)]
    change B T = B R * R.divisor T
    by_cases he : R = T
    · subst T; simp [Prime.divisor]
    have hT' : B T = 0 := by
      by_contra hn
      have := oneNearby hc hb hp hs
      exact he (congrArg Subtype.val (Subsingleton.elim
        (⟨R,hr,hr'⟩ : Nearby B (ν.ι Q.val)) ⟨T,hn,specializes_iff_mem_closure.mp hT⟩))
    simp [Prime.divisor,he,hT'])
  rw [← hV' Q hV] at h₀
  simpa [Prime.divisor] using h₀

theorem noUnitLift (hx : IsNormal X.S) (ν : Normalization P W)
    (y : W.S) (R : Prime X) (hr : ν.ι y ∈ R.locus) :
    (1 : W.F) ∉ LocalImage ν (-R.divisor) (ν.ι y) := by
  rintro ⟨u,hu,hres⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact one_ne_zero (restrictUnique hres ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩)
  obtain ⟨t,ht⟩ := regOfLocal hx (localMono (neg_nonpos.mpr (primeEffective R)) hu)
  have h := Session1.restrict_germ ν.ι y t
  rw [ht] at h
  have he := restrictUnique h hres
  have h1 : ν.ι.stalkMap y t = 1 := IsFractionRing.injective
    (W.S.presheaf.stalk y) W.S.functionField (he.trans (map_one _).symm)
  have hunit : IsUnit t := (isUnit_map_iff (ν.ι.stalkMap y).hom _).mp
    (show IsUnit (ν.ι.stalkMap y t) from h1.symm ▸ isUnit_one)
  have hs := specializes_iff_mem_closure.mpr hr
  have h0 := Scheme.ord_algebraMap_eq_zero_of_isUnit (X := X.S) (x := R.val)
    (hunit.map (X.S.presheaf.stalkSpecializes hs).hom)
  rw [Session3.compatibleGerm R hs,ht] at h0
  have hneg := hu.resolve_left hu0 R hs
  norm_num [Prime.divisor,ord,h0] at hneg

theorem strictDisjoint [IsAlgClosed k] (p : ℕ) [CharP k p] [Fact p.Prime]
    (hx : IsNormal X.S) (ν : Normalization P W) (x : X.S)
    (hc : Order.coheight x = 2) (hp : x ∈ P.locus)
    (R : Prime X) (hr : R ≠ P) (hR : x ∈ R.locus)
    {B : Divisor X} (hb : 0 ≤ B) (hbr : B R = 1)
    (F : Frame X (n+1)) (G : Frame W n) (hres : Residue ν F G)
    (Θ : Divisor W)
    (h : LocalRestriction ν x (F.K+P.divisor+B) (G.K+Θ))
    (hΘ : ∀ T : Prime W, ν.ι T.val = x → Θ T < 1) :
    (1 : W.F) ∈ LocalImage ν (-R.divisor) x := by
  have hzero : LocalRestriction ν x 0 0 :=
    ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,
      fun _ _ => by simp,fun _ _ => by simp⟩
  have h' := hzero.sub h
  rw [show 0 - (F.K+P.divisor+B) = -R.divisor - (F.K+P.divisor+(B-R.divisor)) by abel] at h'
  refine surfaceLift p ν hx F G hres x hc (specializes_iff_mem_closure.mpr hp)
    (B-R.divisor) (-R.divisor) _ h' (fun T => ?_) 1 (fun T hT => ?_) (by simp [Prime.divisor,hr])
  · by_cases he : R = T
    · subst T
      norm_num [Prime.divisor,hbr,Int.fract]
    simpa [Prime.divisor,he] using hb T
  · simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.zero_apply]
    have h₀ : (ord T (1 : W.F) : ℝ) = 0 := by simp [ord]
    linarith only [hΘ T hT,h₀]

theorem noZeroFromPlt (ν : Normalization P W) (hin : Function.Injective ν.ι)
    {K B : Divisor X} (h : Plt K B) (a : Modification Y W) (E : Prime Y) :
    ∃ V : X.S.Opens, genericPoint X.S ∈ V ∧ ContainsZeroCentres K B V ∧
      ν.ι (a.f E.val) ∉ V := by
  let x := ν.ι (a.f E.val)
  have hp : P.val ⤳ x := ν.generic ▸ (genericPoint_specializes (a.f E.val)).map ν.ι.continuous
  have hne : x ≠ P.val := by
    intro he
    have he' : a.f E.val = genericPoint W.S := hin (he.trans ν.generic.symm)
    obtain ⟨U,hu,hi⟩ := Resolution.iso_generic a
    have h₀ := isoCoheight (a := a) E ⟨U,he'.symm ▸ hu,hi⟩
    rw [he',show Order.coheight (genericPoint W.S) = 0 from Order.coheight_top _] at h₀
    exact zero_ne_one h₀
  have hgt : 1 < Order.coheight x := by
    have h' := Order.coheight_add_one_le (show x < P.val from
      lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hp)
        (fun h' => hne ((Scheme.le_iff_specializes.mp h').antisymm hp).eq))
    rw [P.property] at h'
    exact lt_of_lt_of_le (by norm_num) h'
  let V : X.S.Opens := ⟨(closure {x})ᶜ,isClosed_closure.isOpen_compl⟩
  have hsmall (z : X.S) (hz : Order.coheight z ≤ 1) : z ∈ V :=
    fun hm => hgt.not_ge ((Order.coheight_anti
      (Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hm))).trans hz)
  refine ⟨V,hsmall _ (by rw [show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _]; exact zero_le_one),fun Y hy b T hd => ?_,fun hn => hn (subset_closure rfl)⟩
  apply hsmall
  exact (show Order.coheight (b.f T.val) = 1 from Classical.byContradiction
    (fun hn => (h.2 Y hy b T hn 0 hd).false)).le

theorem kltOfPositive [PerfectField k] {K B : Divisor X} (h : LC K B)
    (hzero : ∀ (W : Variety k), IsNormal W.S → ∀ (a : Modification W X) (E : Prime W),
      ¬ LogDiscrepancy a K B E 0) : KltPair K B := by
  refine ⟨h.2.1,h.1,fun W hw a => ?_⟩
  obtain ⟨L,⟨hl,hpush⟩,_⟩ := canonicalLift a h.2.1.1 hw K h.2.1.2.1
  refine ⟨L,hl,hpush,fun E => ?_⟩
  obtain ⟨d,hd,hpos⟩ := h.2.2 W hw a E
  have hd' := hpos.lt_of_ne (fun h => hzero W hw a E (h.symm ▸ hd))
  obtain ⟨M,hm,hpush',hc⟩ := hd
  obtain rfl : L = M := (canonicalLift a h.2.1.1 hw K h.2.1.2.1).unique
    ⟨hl,hpush⟩ ⟨hm,hpush'⟩
  exact ⟨_,hc,sub_lt_self _ hd'⟩

end BCHM.Adjunction
end
