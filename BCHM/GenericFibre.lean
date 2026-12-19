module

public import BCHM.Steps
public import BCHM.Intersection
public import Mathlib.AlgebraicGeometry.ResidueField
public import BCHM.GenericFibreSteps
public import BCHM.Session1.FibreLocalization
public import BCHM.Types.GenericFibre
import BCHM.Session1.FibreComparison
import BCHM.Session1.FibreStructure
import BCHM.Session1.FibreClear
import BCHM.Session1.FibreBoundary
import BCHM.Session1.FibreOperatorFrame
import BCHM.Session1.FibreTower
import BCHM.Session1.Normalize
import BCHM.Session1.GenericPoint
import BCHM.ShortCurve
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace Generic
open CategoryTheory.Limits

variable {Ω : Type u} [Field Ω] {T : Variety Ω}

variable {π : X.S ⟶ U.S}

-- @proof tani:conductor | 8822 | standard
/-- For an inclusion of domains inducing the same fraction field, the dual
of the larger ring over the smaller one is the conductor. Each linear map
is multiplication by its value at one, and every such multiplier occurs. -/
theorem conductor {A B : Type u} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra A B] (hi : Function.Injective (algebraMap A B))
    (hf : ∀ b : B, ∃ a c : A, c ≠ 0 ∧ algebraMap A B c * b = algebraMap A B a) :
    (∀ (f : B →ₗ[A] A) (b : B), algebraMap A B (f b) = algebraMap A B (f 1) * b) ∧
    (∀ a : A, (∀ b : B, algebraMap A B a * b ∈ Set.range (algebraMap A B)) →
      ∃ f : B →ₗ[A] A, f 1 = a) := by
  constructor
  · intro f b
    obtain ⟨a, c, hc, h⟩ := hf b
    have h' : c • b = a • (1 : B) := by simpa [Algebra.smul_def] using h
    have he : c * f b = a * f 1 := by
      simpa only [map_smul, smul_eq_mul] using congrArg f h'
    apply mul_left_cancel₀ (show algebraMap A B c ≠ 0 from (map_ne_zero_iff _ hi).mpr hc)
    rw [← map_mul, he, map_mul, mul_left_comm, h, mul_comm]
  · intro a h
    choose f he using h
    have hadd (x y : B) : f (x+y) = f x + f y := by
      apply hi
      rw [he, map_add, he, he, mul_add]
    have hsmul (c : A) (x : B) : f (c • x) = c • f x := by
      apply hi
      rw [he, Algebra.smul_def, smul_eq_mul, map_mul, he, mul_left_comm]
    refine ⟨⟨⟨f, hadd⟩, hsmul⟩, hi ?_⟩
    change algebraMap A B (f 1) = _
    rw [he, mul_one]

variable [alg : IsAlgClosed k] (hx : IsNormal X.S) (hc : Contraction π)
include alg hx hc

-- @proof tani:normalize | 8812 | research
/-- For a contraction, the reduced geometric generic fibre is integral.
Its finite normalization is projective and normal with dimension equal
to the dimension difference. -/
theorem normalizeFibre [IsAlgClosed Ω] (i : U.F →+* Ω)
    (hi : letI := i.toAlgebra; Algebra.IsAlgebraic U.F Ω) :
    ∃ (T : Variety Ω) (F : Normalized π T), F.i = i ∧
      topologicalKrullDim X.S = topologicalKrullDim T.S + topologicalKrullDim U.S := by
  exact Session1.normalization_of_geometric hx hc (Session1.geometric_contraction π hc hx) i hi

variable [acl : IsAlgClosed Ω] (F : Normalized π T)
include acl F

-- @proof tani:positivity | 8828 | research
/-- Ample, nef and nef nonbig real Cartier divisors restrict to divisors
with the corresponding absolute positivity on the normalized geometric
generic fibre. -/
theorem fibrePositivity (D : Divisor X) (hd : RCartier D) :
    ∃ G, Pull F D G ∧ (Ample π D → AbsAmple G) ∧
      (Nef π D → AbsNef G ∧ (Big π D ↔ AbsBig G)) := by
  obtain ⟨S⟩ := factorGeneric hx hc F
  obtain ⟨L,hw⟩ := S.weilMap hx
  exact ⟨L D,(hw _).pull hd,Normalized.absolute hw hx,fun hn =>
    ⟨Normalized.nef hw hx hc.1 hn,Normalized.big hw hx,Horizontal.big_down S hx hc hw hd⟩⟩

/-- Assemble the two transported summands once a canonical comparison on
the generic stage is given. This part does not use the global-open duality
test in DualCanonical. -/
theorem correctionFromSummands (S : GenericStage F) (K B : Divisor X)
    (hd : QCartier (K+B)) (J E : Divisor S.Y) (L C : Divisor T)
    (hkj : S.a.Weil K J) (hbe : S.a.Weil B E) (he : 0 ≤ E) (her : RationalDiv E)
    (hl : IsCanonical L) (hi : IntegralDiv C) (hc0 : 0 ≤ C)
    (hjl : S.b.toFieldMap.Weil J (L + C)) :
    ∃ (D L G : Divisor T) (m : ℕ), Pull F (K+B) D ∧ IsCanonical L ∧
      0 ≤ G ∧ RationalDiv G ∧ QCartier (L+G) ∧ 0 < m ∧ LinEq (m • D) (m • (L+G)) := by
  obtain ⟨G, heg, hg, hgr, _⟩ := effectiveTransport S.normal S.b E he her
  have hw := combineSummands F S K B J E (L+C) G hkj hbe hjl heg
  rw [add_assoc] at hw
  obtain ⟨hf, hcart⟩ := pullTotalAdjoint hx hc F _ _ hd hw
  refine ⟨L + (C+G), L, C+G, 1, hf, hl, add_nonneg hc0 hg, ?_, hcart,
    one_pos, 1, one_ne_zero, ?_⟩
  · intro P
    obtain ⟨m, hm⟩ := hi P
    obtain ⟨r, hr⟩ := hgr P
    exact ⟨m+r, by simp [hm, hr]⟩
  · intro P
    simp [ord]

open Session1.Transport in
-- @proof TanI | 8822 | frontier
/-- The entire rational Cartier adjoint restricts to a canonical divisor plus
an effective rational boundary term on the normalized reduced geometric
generic fibre, up to rational linear equivalence. No lc claim is required. -/
theorem canonicalCorrection {p : ℕ} [CharP k p] (hp : p.Prime)
    (K B : Divisor X) (hk : IsCanonical K) (hb : 0 ≤ B) (hq : RationalDiv B)
    (hd : QCartier (K+B)) :
    ∃ (D L G : Divisor T) (m : ℕ), Pull F (K+B) D ∧ IsCanonical L ∧
      0 ≤ G ∧ RationalDiv G ∧ QCartier (L+G) ∧ 0 < m ∧ LinEq (m • D) (m • (L+G)) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := U.scalars
  have : CharP U.F p := charP_of_injective_ringHom (algebraMap k U.F).injective p
  have : CharP Ω p := charP_of_injective_ringHom F.i.injective p
  letI := T.scalars
  have : CharP T.F p := charP_of_injective_ringHom (algebraMap Ω T.F).injective p
  obtain ⟨S⟩ := factorGeneric hx hc F
  obtain ⟨A,hA⟩ := S.weilMap hx
  let D := A (K+B)
  have hw : F.totalMap.Weil (K+B) D := hA _
  obtain ⟨hD,hcD⟩ := pullTotalAdjoint hx hc F _ D hd hw
  obtain ⟨J,hJ⟩ := canonicalExists T F.normal
  have hKi := integral_canonical K hk
  have hJi := integral_canonical J hJ
  have hqD := rational_image _ _ _ _ hKi hq hw
  have he : ∃ b : T.F, b ≠ 0 ∧ ∀ Q : Prime T, (p-1 : ℕ) * J Q ≤
      (ord Q b : ℝ) + (p-1 : ℕ) * D Q := by
    by_cases hn : Nonempty (Prime T)
    · obtain ⟨Q⟩ := hn
      obtain ⟨P,_⟩ := hw Q
      obtain ⟨φ,hφ,_⟩ := standard (p := p) hx P K hk
      obtain ⟨ψ,_,hψ⟩ := standard (p := p) F.normal Q J hJ
      exact order_comparison (finite_function T) hx F.normal F.totalMap K B D J hKi hb hJi
        hw (geometric hp S) φ ψ hφ hψ
    exact ⟨1,one_ne_zero,fun Q => (hn ⟨Q⟩).elim⟩
  obtain ⟨b,hb',h⟩ := he
  have hm : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  obtain ⟨G,hg,hgr,hcG,hl⟩ := boundary D J hcD hqD hJi (p-1) hm b hb' h
  exact ⟨D,J,G,p-1,hD,hJ,hg,hgr,hcG,hm,hl⟩

-- @proof tani:spread | 8835 | research
/-- A rational parametrization on the normalized geometric generic fibre
specializes to a rational curve in a closed fibre preserving zero degree
and the given positive upper degree bound. -/
theorem specializeLine (A L : Divisor X) (A' L' : Divisor T) (ha : Pull F A A')
    (hl : Pull F L L') (C : Curve T) (hr : C.Rational) (h0 : degree C L' = 0)
    (hpos : 0 < degree C A') :
    ∃ R : Curve X, R.Rational ∧ R.Vertical π ∧ degree R L = 0 ∧
      0 < degree R A ∧ degree R A ≤ degree C A' := by
  obtain ⟨e,he⟩ := F.scalars hc.1
  let := e.toAlgebra
  obtain ⟨R,hr',hv,hR,hA⟩ := ShortCurve.specializeRational hx π hc.1 T F.normal F.map he
    F.incl F.generic L A L' A' hl ha C hr (fun x y => F.constant _ _) hpos
  exact ⟨R,hr',hv,hR.trans h0,hA.symm ▸ hpos,hA.le⟩

omit acl F in
-- @proof step:nonbig | 8812 | research
/-- A nef nonbig support differing from a rational adjoint by a relatively
ample divisor has a vertical rational null curve of ample degree at most
twice the source dimension. -/
theorem nonbigSupport {p n : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (K B A : Divisor X) (hk : IsCanonical K)
    (hb : 0 ≤ B) (hq : RationalDiv B) (hcq : QCartier (K+B))
    (ha : Ample π A) (hn : Nef π (K+B+A)) (hnb : ¬ Big π (K+B+A)) :
    ∃ R : Curve X, R.Rational ∧ R.Vertical π ∧ degree R (K+B+A) = 0 ∧
      0 < degree R A ∧ degree R A ≤ 2*n := by
  let Ω := AlgebraicClosure U.F
  let i := algebraMap U.F Ω
  have hi : letI := i.toAlgebra; Algebra.IsAlgebraic U.F Ω := by
    unfold i
    rw [toAlgebra_algebraMap]
    exact AlgebraicClosure.isAlgebraic U.F
  obtain ⟨T,F,_,hDim⟩ := normalizeFibre hx hc i hi
  letI := U.scalars
  have : CharP U.F p := charP_of_injective_ringHom (algebraMap k U.F).injective p
  have : CharP Ω p := charP_of_injective_ringHom i.injective p
  obtain ⟨A',ha',hAmp,_⟩ := fibrePositivity hx hc F A (Session1.ampleReal ha)
  obtain ⟨L',hl',_,hN⟩ := fibrePositivity hx hc F (K+B+A) hn.1
  obtain ⟨hn',hb'⟩ := hN hn
  have hnb' : ¬ AbsBig L' := mt hb'.mpr hnb
  obtain ⟨D,J,G,m,hD,hJ,hG,hGr,hqT,hm,hlin⟩ :=
    canonicalCorrection hx hc F hp K B hk hb hq hcq
  have hL : L' = D+A' := hl'.unique hx (hD.add ha')
  obtain ⟨S,f,hs,hf,hA⟩ := hAmp ha
  have hjcopy := hJ
  obtain ⟨d,hd',_⟩ := hjcopy
  have hle : d ≤ n := by
    have hu : 0 ≤ topologicalKrullDim U.S := by
      rw [topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
      exact Order.krullDim_nonneg
    have h : topologicalKrullDim T.S ≤ topologicalKrullDim X.S := by
      rw [hDim]; exact le_add_of_nonneg_right hu
    rw [hd',hd] at h
    exact_mod_cast h
  have hpos : 0 < d := by
    by_contra! hdz
    have hdim : Order.krullDim T.S = 0 := by
      rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := T.S))]
      simpa [topologicalKrullDim,Nat.eq_zero_of_le_zero hdz] using hd'
    have e : A' = L' := by
      ext Q
      have h := Order.coheight_le_krullDim Q.val
      rw [hdim,Q.property] at h
      exact ((by norm_num : ¬ (↑(1 : ℕ∞) : WithBot ℕ∞) ≤ 0) h).elim
    exact hnb' ⟨A',⟨S,f,hs,hf,hA⟩,e.le⟩
  let E := D - (J+G)
  have hreal := Session1.ampleReal hA
  have hrD : RCartier D := by
    have h := Session1.realSub hn'.1 hreal
    rwa [hL,add_sub_cancel_right] at h
  have hrE : RCartier E := Session1.realSub hrD (real_qcartier hqT)
  obtain ⟨z,hz⟩ := hlin
  rw [← smul_sub] at hz
  have htr := degree_of_multiple F.normal hrE hm hz
  let A₀ := A' + E
  have hdeg : ∀ C : Curve T, degree C A₀ = degree C A' := by
    intro C
    simpa only [one_smul,htr,mul_zero,add_zero] using
      linearDegree F.normal C A' E 1 hreal hrE
  have hreal₀ : RCartier A₀ := Session1.realAdd hreal hrE
  have ha₀ : AbsAmple A₀ := by
    refine ⟨S,f,hs,hf,(ampleConeCriterion f hf F.normal _ hreal₀).mpr ?_⟩
    intro α hα hne
    rw [Session1.cone_eq hreal₀ hreal (fun C _ => hdeg C) hα]
    exact Session1.ample_positive f hf F.normal hA α hα hne
  have he : J+G+A₀ = L' := by
    unfold A₀ E
    rw [hL]
    abel
  have hnn : AbsNef (J+G+A₀) := he.symm ▸ hn'
  have hbb : ¬ AbsBig (J+G+A₀) := he.symm ▸ hnb'
  obtain ⟨C,hcR,h0,hposA,hbound⟩ := ShortCurve.shortRationalCurve F.normal F.proj
    hp hd' hpos J G A₀ hJ hG hGr hqT ha₀ hnn hbb
  rw [he] at h0
  rw [hdeg] at hposA hbound
  obtain ⟨R,hrat,hv,hR,hRpos,hRle⟩ :=
    specializeLine hx hc F A _ A' L' ha' hl' C hcR h0 hposA
  exact ⟨R,hrat,hv,hR,hRpos,hRle.trans (hbound.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by norm_num)))⟩
end Generic

end BCHM
end
end
