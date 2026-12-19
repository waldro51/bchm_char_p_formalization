module

public import BCHM.Basic
public import BCHM.Session2.ResolutionStalk
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField
import BCHM.Session2.ResolutionExternal
import BCHM.Session2.ResolutionBlowup
import BCHM.Session2.ResolutionLocus
import BCHM.Session2.ResolutionTransport
import BCHM.Session2.ResolutionPlace
import BCHM.Session2.ResolutionIdeal
import BCHM.Session3.Frames
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

/-! Interface to the accepted strict resolution input and the simultaneous version in §2. -/

def StrictAt (S : Scheme.{u}) (B : Closeds S) (x : S) : Prop :=
  let R := S.presheaf.stalk x
  IsRegularLocalRing R ∧
    ∃ (A : S.affineOpens) (h : x ∈ A.1) (d : ℕ) (t : Fin d → R) (I : Finset (Fin d)),
      ringKrullDim R = d ∧ Ideal.span (Set.range t) = IsLocalRing.maximalIdeal R ∧
      ((Scheme.IdealSheafData.vanishingIdeal B).ideal A).map (S.presheaf.germ A.1 x h).hom =
        Ideal.span {∏ i ∈ I, t i}

def InvertibleAt {S : Scheme.{u}} (I : S.IdealSheafData) (x : S) : Prop :=
  ∃ A : S.affineOpens, x ∈ A.1 ∧ ∃ t : Γ(S, A.1),
    t ∈ nonZeroDivisors _ ∧ I.ideal A = Ideal.span {t}

def BlowupOf {S T : Scheme.{u}} (I : S.IdealSheafData) (f : T ⟶ S) : Prop :=
  (∀ y, InvertibleAt (I.comap f) y) ∧
  ∀ (Z : Scheme.{u}) (g : Z ⟶ S), (∀ z, InvertibleAt (I.comap g) z) →
    ∃! h : Z ⟶ T, h ≫ f = g

def IsoAt {S T : Scheme.{u}} (f : T ⟶ S) (x : S) : Prop :=
  ∃ V : S.Opens, x ∈ V ∧ IsIso (f ∣_ V)

/-- A containment of two finitely generated ideals in a local ring at p
holds after inverting a single element outside p. -/
private theorem clearIdeal {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime T p]
    (I J : Ideal R) (h : I.map (algebraMap R T) ≤ J.map (algebraMap R T)) :
    ∃ f : R, f ∉ p ∧ ∀ (A : Type u) [CommRing A] (φ : R →+* A), IsUnit (φ f) →
      I.map φ ≤ J.map φ := by
  obtain ⟨n,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Ideal.fg_of_isNoetherianRing I)
  have hgen (i : Fin n) : g i ∈ I := by
    rw [← hg]
    exact Submodule.subset_span ⟨i,rfl⟩
  have hlocal (i : Fin n) : ∃ d : R, d ∉ p ∧ d * g i ∈ J := by
    obtain ⟨d,hd,hd'⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl T J (g i)).mp
        (h (Ideal.mem_map_of_mem _ (hgen i)))
    exact ⟨d,Ideal.mem_primeCompl_iff.mp hd,hd'⟩
  choose d hd hd' using hlocal
  refine ⟨∏ i, d i, ?_, fun A _ φ hu => ?_⟩
  · intro h
    obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hd i hi
  rw [← hg, Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  have hi := isUnit_of_dvd_unit (map_dvd φ (Finset.dvd_prod_of_mem d (Finset.mem_univ i))) hu
  have hm := Ideal.mem_map_of_mem φ (hd' i)
  rw [map_mul] at hm
  simpa [← mul_assoc] using (J.map φ).mul_mem_left ↑hi.unit⁻¹ hm

/-- Spread a principal equation for the stalk to an affine neighbourhood
where the same section generates the whole ideal. -/
private theorem spreadIdeal {S : Scheme.{u}} [IsLocallyNoetherian S] (I : S.IdealSheafData)
    (U : S.affineOpens) (x : S) (hu : x ∈ U.val) (t : Γ(S,U.val))
    (h : (I.ideal U).map (S.presheaf.germ U.val x hu).hom =
      Ideal.span {(S.presheaf.germ U.val x hu).hom t}) :
    ∃ V : S.affineOpens, x ∈ V.val ∧ ∃ hV : V.val ≤ U.val,
      I.ideal V = Ideal.span {(S.presheaf.map (homOfLE hV).op).hom t} := by
  let p := U.property.primeIdealOf ⟨x,hu⟩
  let R := S.presheaf.stalk x
  let _ : Algebra Γ(S,U.val) R := S.presheaf.algebra_section_stalk ⟨x,hu⟩
  have : IsLocalization.AtPrime R p.asIdeal := U.property.isLocalization_stalk ⟨x,hu⟩
  have : IsNoetherianRing Γ(S,U.val) := IsLocallyNoetherian.component_noetherian U
  have he : (I.ideal U).map (algebraMap Γ(S,U.val) R) =
      (Ideal.span {t}).map (algebraMap Γ(S,U.val) R) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact h
  obtain ⟨f,hf,hf'⟩ := clearIdeal p.asIdeal _ _ he.le
  obtain ⟨g,hg,hg'⟩ := clearIdeal p.asIdeal _ _ he.ge
  let V := S.affineBasicOpen (U := U) (f*g)
  have hV : V.val ≤ U.val := S.basicOpen_le _
  let φ := (S.presheaf.map (homOfLE hV).op).hom
  let _ := φ.toAlgebra
  have : IsLocalization.Away (f*g) Γ(S,V.val) :=
    U.property.isLocalization_of_eq_basicOpen _ (homOfLE hV) rfl
  have hunit : IsUnit (φ (f*g)) := IsLocalization.Away.algebraMap_isUnit (f*g)
  rw [map_mul] at hunit
  have h1 := isUnit_of_dvd_unit (dvd_mul_right _ _) hunit
  have h2 := isUnit_of_dvd_unit (dvd_mul_left _ _) hunit
  refine ⟨V,?_,hV,?_⟩
  · have hm : U.property.fromSpec p ∈ S.basicOpen (f*g) := by
      change p ∈ U.property.fromSpec ⁻¹ᵁ S.basicOpen (f*g)
      rw [U.property.fromSpec_preimage_basicOpen]
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr
        (fun h => (p.isPrime.mem_or_mem h).elim hf hg)
    rw [show U.property.fromSpec p = x from U.property.fromSpec_primeIdealOf ⟨x,hu⟩] at hm
    exact hm
  · rw [← I.map_ideal hV]
    have heq := le_antisymm (hf' _ φ h1) (hg' _ φ h2)
    rw [Ideal.map_span, Set.image_singleton] at heq
    exact heq

/-- Regular parameters and a product equation on an affine neighbourhood. -/
def AffineStrictAt (S : Scheme.{u}) (B : Closeds S) (x : S) : Prop :=
  IsRegularLocalRing (S.presheaf.stalk x) ∧
    ∃ (U : S.affineOpens) (hu : x ∈ U.val) (n : ℕ) (f : Fin n → Γ(S,U.val))
      (J : Finset (Fin n)),
      (Ideal.span (Set.range (fun i => S.presheaf.germ U.val x hu (f i))) =
        IsLocalRing.maximalIdeal (S.presheaf.stalk x) ∧
        (n : WithBot ℕ∞) = ringKrullDim (S.presheaf.stalk x)) ∧
      (Scheme.IdealSheafData.vanishingIdeal B).ideal U = Ideal.span {∏ i ∈ J, f i}

/-- The stalk condition in StrictAt agrees with the affine local chart
condition used by the external strict resolution statement. -/
theorem strictAt_iff_affine {S : Scheme.{u}} [IsLocallyNoetherian S] (B : Closeds S) (x : S) :
    StrictAt S B x ↔ AffineStrictAt S B x := by
  constructor
  · rintro ⟨hr,U,hu,n,t,J,hd,ht,he⟩
    choose V hv f hf using fun i => S.presheaf.exists_germ_eq (t i)
    let A : S.Opens := ⟨⋂ i, (V i : Set S),isOpen_iInter_of_finite fun i => (V i).isOpen⟩
    obtain ⟨W,hW,hw,hwa⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ A from Set.mem_iInter.mpr hv)
    have hsub (i : Fin n) : W ≤ V i := fun _ h => Set.mem_iInter.mp (hwa h) i
    let g (i) := S.presheaf.map (homOfLE (hsub i)).op (f i)
    have hg (i) : S.presheaf.germ W x hw (g i) = t i := by
      unfold g
      rw [TopCat.Presheaf.germ_res_apply, hf]
    let I := Scheme.IdealSheafData.vanishingIdeal B
    have hgen : (I.ideal ⟨W,hW⟩).map (S.presheaf.germ W x hw).hom =
        Ideal.span {(S.presheaf.germ W x hw).hom (∏ i ∈ J, g i)} := by
      rw [Resolution.ideal_germ I x ⟨W,hW⟩ U hw hu, he, map_prod]
      congr 2
      exact Finset.prod_congr rfl fun i _ => (hg i).symm
    obtain ⟨D,hD,hDW,hI⟩ := spreadIdeal I ⟨W,hW⟩ x hw _ hgen
    let l := (S.presheaf.map (homOfLE hDW).op).hom
    have hl : (fun i => S.presheaf.germ D.val x hD (l (g i))) = t := by
      funext i
      exact (TopCat.Presheaf.germ_res_apply _ (homOfLE hDW) _ _ (g i)).trans (hg i)
    refine ⟨hr,D,hD,n,fun i => l (g i),J,⟨by rw [hl,ht],hd.symm⟩,?_⟩
    exact hI.trans (by rw [map_prod])
  · rintro ⟨hr,U,hu,n,f,J,⟨ht,hd⟩,he⟩
    refine ⟨hr,U,hu,n,fun i => S.presheaf.germ U.val x hu (f i),J,hd.symm,ht,?_⟩
    rw [he, Ideal.map_span, Set.image_singleton, map_prod]


private theorem blowupIso {S T : Scheme.{u}} (I : S.IdealSheafData) (f : T ⟶ S)
    (h : BlowupOf I f) :
    Stacks.Divisors.IsEffectiveCartierDivisor (I.comap f) ∧
      ∃ e : T ≅ blowUp I, e.hom ≫ blowUpToBase I = f := by
  have hf : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap f) := by
    refine Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen _ fun x => ?_
    obtain ⟨U, hx, t, ht, hgen⟩ := h.1 x
    exact ⟨_, U.property, hx, t, isRegular_iff_mem_nonZeroDivisors.mpr ht, hgen⟩
  have hb := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I
  obtain ⟨g, hg, _⟩ := h.2 (blowUp I) (blowUpToBase I) (by
    intro y
    obtain ⟨V, hV, hy, b, hb', he⟩ :=
      Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor _ hb y
    exact ⟨⟨V,hV⟩, hy, b, isRegular_iff_mem_nonZeroDivisors.mp hb', he⟩)
  let i := blowUpLift I f hf
  have hi : i ≫ blowUpToBase I = f := blowUpLift_comp I f hf
  have hig : i ≫ g = 𝟙 _ := (h.2 T f h.1).unique (by rw [Category.assoc, hg, hi]) (Category.id_comp _)
  have hgi : g ≫ i = 𝟙 _ :=
    (blowUpLift_unique I (blowUpToBase I) hb (g ≫ i) (by rw [Category.assoc, hi, hg])).trans
      (blowUpLift_unique I _ hb (𝟙 _) (Category.id_comp _)).symm
  exact ⟨hf, ⟨i, g, hig, hgi⟩, hi⟩

/-- Convert a scheme-theoretic blowup satisfying the strict crossings and
isomorphism conditions into a projective modification of varieties.
The order of the affine data matches the resolution statement. -/
theorem strictModificationOfBlowup (B : Closeds X.S) (hb : B ≠ ⊤)
    (I : X.S.IdealSheafData) (T : Scheme.{u}) (π : T ⟶ X.S)
    (hs : (I.support : Set X.S) ⊆ B)
    (hπ : (∀ x : T, ∃ (U : T.affineOpens) (f : Γ(T,U.val)),
        x ∈ U.val ∧ f ∈ nonZeroDivisors _ ∧ (I.comap π).ideal U = Ideal.span {f}) ∧
      ∀ (S : Scheme.{u}) (g : S ⟶ X.S), (∀ x : S, ∃ (U : S.affineOpens) (f : Γ(S,U.val)),
        x ∈ U.val ∧ f ∈ nonZeroDivisors _ ∧ (I.comap g).ideal U = Ideal.span {f}) →
          ∃! a : S ⟶ T, a ≫ π = g)
    (hstrict : ∀ y, AffineStrictAt T (B.preimage π.continuous) y)
    (hopen : ∃ U : X.S.Opens, (U : Set X.S) = {x | AffineStrictAt X.S B x} ∧ IsIso (π ∣_ U)) :
    ∃ (Y : Variety k) (a : Modification Y X), BlowupOf I a.f ∧
      (∀ y, StrictAt Y.S (B.preimage a.f.continuous) y) ∧
      (∀ x, StrictAt X.S B x → IsoAt a.f x) := by
  have hbπ : BlowupOf I π := by
    refine ⟨fun x => ?_, fun S g h => hπ.2 S g fun x => ?_⟩
    · obtain ⟨U,f,hx,hf,h⟩ := hπ.1 x
      exact ⟨U,hx,f,hf,h⟩
    · obtain ⟨U,hx,f,hf,he⟩ := h x
      exact ⟨U,f,hx,hf,he⟩
  have hn : I ≠ ⊥ := by
    intro h
    apply hb
    apply top_unique
    have hs' : I.support ≤ B := hs
    rwa [h, Scheme.IdealSheafData.support_bot] at hs'
  obtain ⟨-,e,he⟩ := blowupIso I π hbπ
  have := isIntegral_blowUp I hn
  have := AlgebraicGeometry.IsIntegral.of_isIso e.inv
  have hp : IsProjectiveMorphism π := by
    rw [← he]
    exact Stacks.HProjective.IsHProjective.comp_isClosedImmersion e.hom
      (Resolution.projective_blowUp (X := X) I)
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hbir : IsBirational π := by
    apply Resolution.birational_of_section e.inv π
    rw [← he, e.inv_hom_id_assoc]
    exact isBirational_blowUpToBase I hn
  let Y : Variety k := ⟨T, π ≫ X.toSpec, Resolution.quasiProjective_comp (X := X) π hp⟩
  obtain ⟨a,ha⟩ := Resolution.modification_of_birational (T := Y) (X := X) π ⟨hp,rfl⟩ hbir
  refine ⟨Y,a,?_⟩
  rw [ha]
  obtain ⟨U,hU,hiso⟩ := hopen
  refine ⟨hbπ,fun y => (strictAt_iff_affine _ _).mpr (hstrict y),fun x hx => ⟨U,?_,hiso⟩⟩
  change x ∈ (U : Set X.S)
  rw [hU]
  exact (strictAt_iff_affine _ _).mp hx

-- @proof Res | 338 | hard
/-- Specialize the accepted strict log resolution theorem over a field of finite
p-rank. Blow up an ideal supported in the given proper closed set, make the source
regular with reduced strict crossings over that set and preserve every prior
strict crossing point. This is the interface to the external resolution proof. -/
theorem strictLogResolution {p : ℕ} [Fact p.Prime] [CharP k p]
    (hr : (frobenius k p).Finite) (X : Variety k) (B : Closeds X.S) (hb : B ≠ ⊤)
    (hreg : ∀ x, x ∉ B → IsRegularLocalRing (X.S.presheaf.stalk x)) :
    ∃ (I : X.S.IdealSheafData) (Y : Variety k) (a : Modification Y X),
      I.support ≤ B ∧ BlowupOf I a.f ∧
      (∀ y, StrictAt Y.S (B.preimage a.f.continuous) y) ∧
      (∀ x, StrictAt X.S B x → IsoAt a.f x) := by
  have := X.compact
  have := X.locallyFiniteType
  have := X.quasiProjective.isSeparated
  have : QuasiCompact X.toSpec := quasiCompact_of_compactSpace _
  have hs : {x | ¬ IsRegularLocalRing (X.S.presheaf.stalk x)} ⊆ (B : Set X.S) :=
    fun x hx => by_contra fun h => hx (hreg x h)
  have hi : interior (B : Set X.S) = ∅ := by
    apply interior_eq_empty_iff_dense_compl.mpr
    apply B.isClosed.isOpen_compl.dense
    exact Set.nonempty_compl.mpr fun h => hb (Closeds.ext h)
  obtain ⟨I,T,π,hs',hπ,_,_,ht,_,ho⟩ :=
    Desingularization.logResolutionFFiniteField k p hr X.S X.toSpec B hs hi
  obtain ⟨Y,a,ha⟩ := strictModificationOfBlowup B hb I T π hs' hπ ht ho
  exact ⟨I,Y,a,hs',ha⟩

/-- A finite Frobenius gives a finite list of field generators over the
subfield of p-th powers.  We state the conclusion as an induction principle
for subfields, to avoid identifying two different algebra structures on k. -/
private theorem finiteFrobeniusGenerators {p : ℕ} [Fact p.Prime] [CharP k p]
    (hr : (frobenius k p).Finite) :
    ∃ s : Finset k, ∀ (F : Subfield k), (∀ x : k, x ^ p ∈ F) →
      (∀ x ∈ s, x ∈ F) → ∀ x, x ∈ F := by
  let _ := (frobenius k p).toAlgebra
  let _ : Module k k := Algebra.toModule
  have : Module.Finite k k := hr
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := k)
  refine ⟨s, fun F hp hsF x => ?_⟩
  have hx : x ∈ Submodule.span k (s : Set k) := hs.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact hsF y hy
  | zero => exact zero_mem F
  | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | smul a _ _ hy => exact mul_mem (hp a) hy

-- @proof res:rank | 354 | standard
/-- For a finitely generated field extension of a field of finite p-rank the
Frobenius of the extension is also finite. -/
theorem finiteFrobeniusExtension {p : ℕ} [Fact p.Prime] [CharP k p]
    (hr : (frobenius k p).Finite) (L : Type u) [Field L] [Algebra k L]
    [CharP L p] (hgen : ∃ t : Finset L, IntermediateField.adjoin k (t : Set L) = ⊤) : (frobenius L p).Finite := by
  obtain ⟨s, hs⟩ := finiteFrobeniusGenerators hr
  obtain ⟨t, ht⟩ := hgen
  let _ := (frobenius L p).toAlgebra
  let _ : Module L L := Algebra.toModule
  let U : Set L := (algebraMap k L '' (s : Set k)) ∪ (t : Set L)
  let E := IntermediateField.adjoin L U
  have hpow (y : L) : y ^ p ∈ E := E.algebraMap_mem y
  have hbase (x : k) : algebraMap k L x ∈ E := by
    apply hs (E.toSubfield.comap (algebraMap k L)) _ _ x
    · intro y
      change algebraMap k L (y ^ p) ∈ E
      rw [map_pow]
      exact hpow _
    · intro y hy
      exact IntermediateField.subset_adjoin L U (Or.inl ⟨y, hy, rfl⟩)
  have htop : E = ⊤ := by
    apply top_unique
    intro y hymem
    clear hymem
    have hy : y ∈ IntermediateField.adjoin k (t : Set L) := by rw [ht]; exact trivial
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz => exact IntermediateField.subset_adjoin L U (Or.inr hz)
    | algebraMap z => exact hbase z
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | inv _ _ h => exact inv_mem h
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  have : Finite U := ((s.finite_toSet.image _).union t.finite_toSet).to_subtype
  have hfin : FiniteDimensional L E :=
    IntermediateField.finiteDimensional_adjoin fun y _ =>
      IsIntegral.of_pow (Fact.out (p := p.Prime)).pos
        (show _root_.IsIntegral L (y ^ p) from isIntegral_algebraMap (x := y))
  rw [htop] at hfin
  exact Module.Finite.equiv (IntermediateField.topEquiv (F := L) (E := L)).toLinearEquiv

/-- The residue-field hypothesis of strict resolution follows from the
finite Frobenius of the ground field, at arbitrary scheme points. -/
theorem finiteFrobeniusResidue {p : ℕ} [Fact p.Prime] [CharP k p]
    (hr : (frobenius k p).Finite) (X : Variety k) (x : X.S)
    (q : ℕ) [Fact q.Prime] [hq : CharP (X.S.residueField x) q] :
    (frobenius (X.S.residueField x) q).Finite := by
  obtain ⟨n, i, _, _, hi⟩ := X.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
  have : LocallyOfFiniteType X.toSpec := by rw [← hi]; infer_instance
  let : Algebra k (X.S.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  have : Algebra.EssFiniteType k (X.S.residueField x) := residueField_essFiniteType k X.toSpec x
  have hp : CharP (X.S.residueField x) p :=
    charP_of_injective_ringHom (algebraMap k (X.S.residueField x)).injective p
  obtain rfl := CharP.eq _ hp hq
  exact finiteFrobeniusExtension hr _ (IntermediateField.fg_top k _)

structure Place (X : Variety k) where
  T : Variety k
  normal : IsNormal T.S
  a : Modification T X
  E : Prime T

def Place.value (v : Place X) (t : X.F) : ℤ := ord v.E (v.a.pull t)
def Place.center (v : Place X) := v.a.f v.E.val

def Displays (a : Modification W X) (v : Place X) : Prop :=
  ∃ E : Prime W, ∀ t : X.F, ord E (a.pull t) = v.value t

def Exceptional (a : Modification W X) (E : Prime W) : Prop :=
  Order.coheight (a.f E.val) ≠ 1

structure Markings (X : Variety k) where
  closedSets : Finset (Closeds X.S)
  proper : ∀ Z ∈ closedSets, Z ≠ ⊤
  ideals : Finset X.S.IdealSheafData
  nonzero : ∀ I ∈ ideals, I.support ≠ ⊤
  models : Finset (Σ T : Variety k, Modification T X)
  places : Finset (Place X)
  exceptional : ∀ v ∈ places, Exceptional v.a v.E

def Markings.closedUnion (M : Markings X) : Closeds X.S :=
  M.closedSets.sup id ⊔ M.ideals.sup (fun I => I.support)

def Markings.GoodOn (M : Markings X) (V : X.S.Opens) : Prop :=
  (∀ x ∈ V, StrictAt X.S M.closedUnion x) ∧
  (∀ I ∈ M.ideals, ∀ x ∈ V, InvertibleAt I x) ∧
  (∀ T ∈ M.models, IsIso (T.2.f ∣_ V)) ∧ (∀ v ∈ M.places, v.center ∉ V)

def Markings.Resolved (M : Markings X) (V : X.S.Opens) (a : Modification W X) : Prop :=
  IsIso (a.f ∣_ V) ∧ IsNormal W.S ∧
  (∀ T ∈ M.models, ∃ b : W.S ⟶ T.1.S, b ≫ T.2.f = a.f) ∧
  (∀ v ∈ M.places, Displays a v) ∧
  (∀ I ∈ M.ideals, ∀ x, InvertibleAt (I.comap a.f) x) ∧
  (∃ B : Closeds W.S, M.closedUnion.preimage a.f.continuous ≤ B ∧
    (∀ w, ¬IsoAt a.f (a.f w) → w ∈ B) ∧ (∀ w, StrictAt W.S B w)) ∧
  (∃ G : Divisor W, Cartier G ∧ 0 ≤ G ∧ Ample a.f (-G) ∧
    ∀ E, G E ≠ 0 ↔ Exceptional a E)

-- @proof res:display | 404 | hard
/-- One can display a prescribed exceptional divisorial place on a normal
projective modification which is an isomorphism away from the centre. -/
theorem displayPlace (h : IsNormal X.S) (v : Place X) (he : Exceptional v.a v.E) :
    ∃ (T : Variety k) (a : Modification T X), IsNormal T.S ∧ Displays a v ∧
      ∀ x : X.S, x ∉ closure {v.center} → IsoAt a.f x := by
  exact Resolution.display h v.a v.normal v.E

/-- At a regular point away from a marking the empty product gives a
local equation in a regular system of parameters. -/
theorem strictAway {S : Scheme.{u}} {B : Closeds S} {x : S} (hx : x ∉ B)
    (hr : IsRegularLocalRing (S.presheaf.stalk x)) : StrictAt S B x := by
  let R := S.presheaf.stalk x
  obtain ⟨s, hcard, hspan⟩ :=
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  let t : Fin s.card → R := fun i => e i
  obtain ⟨U, hU, hxU, hsub⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ B.compl from hx)
  refine ⟨hr, ⟨U, hU⟩, hxU, s.card, t, ∅, ?_, ?_, ?_⟩
  · exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm.trans
      (congrArg (fun n : ℕ => (n : WithBot ℕ∞)) hcard.symm)
  · have ht : Set.range t = (s : Set R) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).property
      · intro hz
        exact ⟨e.symm ⟨z, hz⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)⟩
    rw [ht]
    exact hspan
  · have he : hU.fromSpec ⁻¹' (B : Set S) = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz =>
        hsub (hU.opensRange_fromSpec.le ⟨z, rfl⟩) hz
    change (PrimeSpectrum.vanishingIdeal (hU.fromSpec ⁻¹' (B : Set S))).map _ = _
    erw [he, PrimeSpectrum.vanishingIdeal_empty, Ideal.map_top, Finset.prod_empty,
      Ideal.span_singleton_one]

-- @supports res:support
-- @proof res:initial | 427 | hard
/-- Resolving just the singular locus first gives a regular model with
a relatively anti-ample effective exceptional divisor, without modifying
the regular locus of the base. -/
theorem initialResolution {p : ℕ} [Fact p.Prime] [CharP k p]
    (hr : (frobenius k p).Finite) (hx : IsNormal X.S) :
    ∃ (T : Variety k) (u : Modification T X) (G : Divisor T),
      (∀ t, IsRegularLocalRing (T.S.presheaf.stalk t)) ∧
      (∀ x, IsRegularLocalRing (X.S.presheaf.stalk x) → IsoAt u.f x) ∧
      Cartier G ∧ 0 ≤ G ∧ Ample u.f (-G) ∧ (∀ E, G E ≠ 0 ↔ Exceptional u E) := by
  obtain ⟨n, i, _, _, hi⟩ := X.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
  have : LocallyOfFiniteType X.toSpec := by rw [← hi]; infer_instance
  have hopen := (Scheme.isJ2_of_locallyOfFiniteType_over_field k X.toSpec).isOpen_regularLocus (𝟙 X.S)
  let B : Closeds X.S := ⟨_, hopen.isClosed_compl⟩
  have hb : B ≠ ⊤ := by
    have hη : IsRegularLocalRing (X.S.presheaf.stalk (genericPoint X.S)) :=
      inferInstanceAs (IsRegularLocalRing X.S.functionField)
    intro h
    exact (show genericPoint X.S ∈ B by rw [h]; exact trivial) hη
  obtain ⟨I, T, a, hs, hI, ht, ha⟩ := strictLogResolution hr X B hb
    fun x h => Classical.byContradiction h
  have hreg (t : T.S) := (ht t).1
  obtain ⟨hJ,e,he⟩ := blowupIso I a.f hI
  obtain ⟨G,hG⟩ := Resolution.blowup_polar hx a (Resolution.normal_of_regular (X := T) hreg)
    I hJ e he (by
      intro x hx' h
      have : IsDiscreteValuationRing (X.S.presheaf.stalk x) := Comparison.primeDVR hx ⟨x, hx'⟩
      exact hs h (inferInstanceAs (IsRegularLocalRing (X.S.presheaf.stalk x))))
  exact ⟨T, a, G, hreg, fun x h => ha _ (strictAway (fun h' => h' h) h), hG⟩

-- @supports res:graph
-- @proof res:product | 441 | standard
/-- In a local domain a nonzero principal product of two ideals has
principal factors. Iterate this calculation on each blowup chart. -/
theorem principalFactors {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    (I J : Ideal R) (a : R) (ha : a ≠ 0) (h : I*J = Ideal.span {a}) :
    ∃ b c : R, I = Ideal.span {b} ∧ J = Ideal.span {c} := by
  -- Some pure product generates (a), since otherwise IJ ⊆ a 𝔪.
  have hprod : ∃ b ∈ I, ∃ c ∈ J, ∃ u : R, IsUnit u ∧ b * c = a * u := by
    by_contra hnone
    have hle : I * J ≤ Ideal.span {a} * IsLocalRing.maximalIdeal R := by
      refine Ideal.mul_le.mpr fun b hb c hc => ?_
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (h ▸ Ideal.mul_mem_mul hb hc)
      exact Ideal.mem_span_singleton_mul.mpr
        ⟨u, fun hunit => hnone ⟨b, hb, c, hc, u, hunit, hu⟩, hu.symm⟩
    obtain ⟨u, hu, heq⟩ := Ideal.mem_span_singleton_mul.mp
      (hle (show a ∈ I * J by rw [h]; exact Ideal.mem_span_singleton_self _))
    have : u = 1 := mul_left_cancel₀ ha (heq.trans (mul_one a).symm)
    exact (show ¬IsUnit u from hu) (this.symm ▸ isUnit_one)
  obtain ⟨b, hb, c, hc, u, hu, heq⟩ := hprod
  have hbc : b * c ≠ 0 := heq.symm ▸ mul_ne_zero ha hu.ne_zero
  have hgen : I * J = Ideal.span {b} * Ideal.span {c} := by
    rw [h, Ideal.span_singleton_mul_span_singleton, heq, Ideal.span_singleton_mul_right_unit hu]
  have hbl := (Ideal.span_singleton_le_iff_mem I).mpr hb
  have hcl := (Ideal.span_singleton_le_iff_mem J).mpr hc
  refine ⟨b, c, le_antisymm ?_ hbl, le_antisymm ?_ hcl⟩
  · apply (Ideal.span_singleton_mul_left_mono (right_ne_zero_of_mul hbc)).mp
    rw [← hgen]
    exact Ideal.mul_mono_right hcl
  · apply (Ideal.span_singleton_mul_left_mono (left_ne_zero_of_mul hbc)).mp
    rw [mul_comm J, mul_comm (Ideal.span {c}), ← hgen]
    exact Ideal.mul_mono_left hbl

-- @supports res:support
-- @proof res:graph | 437 | hard
/-- The common graph followed by the product blowup dominates the
prescribed models, makes the ideals invertible and preserves the good open. -/
theorem markedGraph (hx : IsNormal X.S) (M : Markings X) (V : X.S.Opens) (hV : M.GoodOn V)
    (u : Modification Y X) (hu : IsIso (u.f ∣_ V)) :
    ∃ (T : Variety k) (a : Modification T X) (b : Modification T Y),
      b.f ≫ u.f = a.f ∧ IsIso (a.f ∣_ V) ∧
      (∀ Z ∈ M.models, ∃ f : T.S ⟶ Z.1.S, f ≫ Z.2.f = a.f) ∧
      (∀ I ∈ M.ideals, ∀ x, InvertibleAt (I.comap a.f) x) := by
  obtain ⟨S, b, hb, hS⟩ := Resolution.finite_graph u M.models V hu hV.2.2.1
  obtain ⟨T, c, hc, hT⟩ := Resolution.blowUp_family (Resolution.compose u b) M.ideals
    V hb M.nonzero hV.2.1
  refine ⟨T, Resolution.compose (Resolution.compose u b) c,
    Resolution.compose b c, Category.assoc _ _ _, hc, ?_, hT⟩
  intro Z hZ
  obtain ⟨g, hg⟩ := hS Z hZ
  exact ⟨c.f ≫ g.f, (Category.assoc _ _ _).trans (congrArg (c.f ≫ ·) hg)⟩

-- @supports res:support
-- @proof res:persist | 425 | standard
/-- A displayed valuation stays displayed on any dominating normal
projective birational model, by the isomorphism at its generic divisor. -/
theorem displayPersists (v : Place X) (a : Modification Y X) (b : Modification W Y)
    (c : Modification W X) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (hc : b.f ≫ a.f = c.f) (hv : Displays a v) : Displays c v := by
  obtain ⟨E, hE⟩ := hv
  obtain ⟨w, hwE⟩ := Resolution.surjective b E.val
  have hp : Order.coheight (b.f w) = 1 := hwE.symm ▸ E.property
  refine ⟨⟨w, Resolution.coheight_one b hy w hp⟩, fun t => ?_⟩
  change W.S.ord (c.pull t) w = _
  rw [← Resolution.pull_comp a b c hc, Resolution.ord_pull b hy w hp, hwE]
  exact hE t

-- @supports res:polar
-- @proof res:exceptional | 460 | hard
/-- Over a regular target, subtract a very ample divisor avoiding all
exceptional primes from the pullback of its pushforward. -/
theorem exceptionalPolarization (a : Modification W Y)
    (hy : ∀ y, IsRegularLocalRing (Y.S.presheaf.stalk y))
    (hw : ∀ w, IsRegularLocalRing (W.S.presheaf.stalk w)) :
    ∃ G : Divisor W, Cartier G ∧ 0 ≤ G ∧ Ample a.f (-G) ∧
      ∀ E ∈ G.support, Exceptional a E := by
  obtain ⟨G,hg,he,ha,hs⟩ := Resolution.polar a hy hw
  exact ⟨G,hg,he,Session1.ampleOfCartier ha,hs⟩

-- @supports res:support
-- @proof res:polar | 470 | hard
/-- Combine exceptional polarizations and add a small multiple of the
remaining exceptional primes before clearing denominators. -/
theorem compositePolarization (hx : IsNormal X.S)
    (u : Modification Y X) (v : Modification W Y) (a : Modification W X)
    (ha : v.f ≫ u.f = a.f)
    (hy : ∀ y, IsRegularLocalRing (Y.S.presheaf.stalk y))
    (hw : ∀ w, IsRegularLocalRing (W.S.presheaf.stalk w))
    (D : Divisor Y) (hd : Cartier D) (he : 0 ≤ D) (hp : Ample u.f (-D))
    (hs : ∀ E ∈ D.support, Exceptional u E) :
    ∃ G : Divisor W, Cartier G ∧ 0 ≤ G ∧ Ample a.f (-G) ∧
      ∀ E, G E ≠ 0 ↔ Exceptional a E := by
  exact Resolution.composite_polar hx u v a ha hy hw D hd he hp hs

theorem strictRestrict {S T : Scheme.{u}} {B : Closeds S} {C : Closeds T}
    (q : T ⟶ S) (V : S.Opens) (hi : IsIso (q ∣_ V))
    (hc : ∀ x, q x ∈ V → (x ∈ C ↔ q x ∈ B))
    (x : T) (hx : q x ∈ V) (h : StrictAt S B (q x)) : StrictAt T C x := by
  obtain ⟨hr, U, hu, d, t, I, hd, hgen, hI⟩ := h
  obtain ⟨W, hW, hw, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  obtain ⟨hiso, hg⟩ := Resolution.restrict_germ B C q V hi hc x hx U ⟨W, hW⟩ hu hw
  let e := (asIso (q.stalkMap x)).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e, ⟨W, hW⟩, hw, d, e ∘ t, I, ?_, ?_, ?_⟩
  · exact (ringKrullDim_eq_of_ringEquiv e).symm.trans hd
  · rw [Set.range_comp, ← Ideal.map_span, hgen, IsLocalRing.map_ringEquiv_maximalIdeal]
  · rw [← hg, hI, Ideal.map_span, Set.image_singleton, map_prod]
    rfl

private theorem markingsProper (M : Markings X) : genericPoint X.S ∉ M.closedUnion := by
  have aux {α : Type u} (F : Finset α) (f : α → Closeds X.S) (h : ∀ z ∈ F, f z ≠ ⊤) :
      genericPoint X.S ∉ F.sup f := by
    induction F using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact fun h => h.elim
    | @insert a F ha ih =>
      rw [Finset.sup_insert]
      exact fun hz => hz.elim (Resolution.generic_not_mem (X := X) _
        (h a (Finset.mem_insert_self _ _))) (ih fun z hz => h z (Finset.mem_insert_of_mem hz))
  exact fun h => h.elim (aux M.closedSets id M.proper) (aux M.ideals _ M.nonzero)

/-- Keep the maps to the display models as modifications, so that we may
compare valuations on any further normal model. -/
private theorem prepareModels (hx : IsNormal X.S) (M : Markings X) (V : X.S.Opens)
    (hV : M.GoodOn V) (u : Modification Y X) (hu : IsIso (u.f ∣_ V)) :
    ∃ (T : Variety k) (a : Modification T X) (b : Modification T Y),
      b.f ≫ u.f = a.f ∧ IsIso (a.f ∣_ V) ∧
      (∀ Z ∈ M.models, ∃ f : T.S ⟶ Z.1.S, f ≫ Z.2.f = a.f) ∧
      (∀ I ∈ M.ideals, ∀ x, InvertibleAt (I.comap a.f) x) ∧
      (∀ (W : Variety k) (r : Modification W T) (s : Modification W X),
        IsNormal W.S → r.f ≫ a.f = s.f → ∀ v ∈ M.places, Displays s v) := by
  have hm : ∀ v : M.places, ∃ A : Σ Z : Variety k, Modification Z X,
      IsNormal A.1.S ∧ Displays A.2 v.val ∧ IsIso (A.2.f ∣_ V) := by
    intro v
    obtain ⟨Z, a, hn, hd, hi⟩ := displayPlace hx v.val (M.exceptional _ v.property)
    refine ⟨⟨Z, a⟩, hn, hd, Resolution.iso_of_local a.f V fun x hx => hi x fun hc => ?_⟩
    exact hV.2.2.2 _ v.property ((specializes_iff_mem_closure.mpr hc).mem_open V.isOpen hx)
  choose A hA hd hi using hm
  obtain ⟨Z, d, hdV, hZ⟩ := Resolution.finite_graph u (M.places.attach.image A) V hu (by
    intro B hB
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hB
    exact hi v)
  obtain ⟨T, a, b, hb, ha, hmod, hI⟩ := markedGraph hx M V hV (Resolution.compose u d) hdV
  refine ⟨T, a, Resolution.compose d b, (Category.assoc _ _ _).trans hb, ha, hmod, hI, ?_⟩
  intro W r s hw hs v hv
  let v' : M.places := ⟨v, hv⟩
  obtain ⟨g, hg⟩ := hZ (A v') (Finset.mem_image_of_mem A (Finset.mem_attach _ v'))
  refine displayPersists v (A v').2 (Resolution.compose g (Resolution.compose b r))
    s (hA v') hw ?_ (hd v')
  change ((r.f ≫ b.f) ≫ g.f) ≫ (A v').2.f = s.f
  rw [Category.assoc, hg, Category.assoc]
  exact (congrArg (r.f ≫ ·) hb).trans hs

/-- Enlarge the prescribed good open by a dense open on which both
intermediate modifications are isomorphisms. This works even if the
prescribed good open is empty. -/
private theorem resolveGraph {p : ℕ} [Fact p.Prime] [CharP k p] (hr : (frobenius k p).Finite)
    (M : Markings X) (V : X.S.Opens) (hV : M.GoodOn V) (u : Modification Y X)
    (hy : ∀ y, IsRegularLocalRing (Y.S.presheaf.stalk y))
    (a : Modification U X) (ha : IsIso (a.f ∣_ V)) :
    ∃ (T : Variety k) (c : Modification T U) (B : Closeds T.S),
      IsIso ((c.f ≫ a.f) ∣_ V) ∧ M.closedUnion.preimage (c.f ≫ a.f).continuous ≤ B ∧
      (∀ w, ¬IsoAt (c.f ≫ a.f) ((c.f ≫ a.f) w) → w ∈ B) ∧
      (∀ w, StrictAt T.S B w) := by
  obtain ⟨U₁, hg₁, hi₁⟩ := Resolution.iso_generic a
  obtain ⟨U₂, hg₂, hi₂⟩ := Resolution.iso_generic u
  let G := V ⊔ (U₁ ⊓ U₂)
  let Z := M.closedUnion ⊔ G.compl
  let C := Z.preimage a.f.continuous
  have hC : C ≠ ⊤ := by
    obtain ⟨x, hx⟩ := Resolution.surjective a (genericPoint X.S)
    intro h
    have hz : a.f x ∈ Z := show x ∈ C by rw [h]; exact trivial
    rw [hx] at hz
    exact hz.elim (markingsProper M) (fun h => h (Or.inr ⟨hg₁, hg₂⟩))
  have hreg : ∀ x, x ∉ C → IsRegularLocalRing (U.S.presheaf.stalk x) := by
    intro x hx
    have hg : a.f x ∈ G := Classical.byContradiction fun hn => hx (Or.inr hn)
    rcases hg with hv | ⟨h₁, h₂⟩
    · exact (Resolution.regular_iff_iso a.f V ha x hv).mp (hV.1 _ hv).1
    · obtain ⟨y, hyx⟩ := Resolution.surjective u (a.f x)
      apply (Resolution.regular_iff_iso a.f U₁ hi₁ x h₁).mp
      rw [← hyx]
      exact (Resolution.regular_iff_iso u.f U₂ hi₂ y (hyx.symm ▸ h₂)).mpr (hy y)
  obtain ⟨_, T, c, _, _, hs, hi⟩ := strictLogResolution hr U C hC hreg
  have hc : IsIso (c.f ∣_ a.f ⁻¹ᵁ V) := by
    apply Resolution.iso_of_local
    intro x hx
    apply hi x
    refine strictRestrict (B := M.closedUnion) a.f V ha ?_ x hx (hV.1 _ hx)
    intro z hz
    exact ⟨fun h => h.elim id (fun h => (h (Or.inl hz)).elim), Or.inl⟩
  have hZ : IsIso ((c.f ≫ a.f) ∣_ Z.compl) := by
    apply Resolution.restrict_comp
    · exact Resolution.iso_of_local _ _ fun x hx => hi x (strictAway hx (hreg x hx))
    · refine Resolution.iso_of_local _ _ fun x hx => ?_
      have hg : x ∈ G := Classical.byContradiction fun hn => hx (Or.inr hn)
      exact hg.elim (fun hv => ⟨V, hv, ha⟩) (fun h => ⟨U₁, h.1, hi₁⟩)
  refine ⟨T, c, C.preimage c.f.continuous, Resolution.restrict_comp _ _ _ hc ha,
    fun _ h => Or.inl h, ?_, hs⟩
  intro w hw
  by_contra hn
  exact hw ⟨Z.compl, hn, hZ⟩

-- @proof res:support | 387 | research
/-- Simultaneously resolve the closed markings and ideals, dominate the specified
models, display the prescribed places and provide an effective exceptional divisor
with relatively ample negative. Preserve the specified good open. -/
theorem simultaneousResolution {p : ℕ} [Fact p.Prime] [CharP k p]
    (hr : (frobenius k p).Finite) (hx : IsNormal X.S) (M : Markings X)
    (V : X.S.Opens) (hV : M.GoodOn V) :
    ∃ (T : Variety k) (a : Modification T X), M.Resolved V a := by
  obtain ⟨Y, u, D, hy, hi, hd, he, hp, hs⟩ := initialResolution hr hx
  have hu := Resolution.iso_of_local u.f V (fun x h => hi x (hV.1 _ h).1)
  obtain ⟨U, a, b, hb, ha, hmod, hI, hplaces⟩ := prepareModels hx M V hV u hu
  obtain ⟨T, c, B, hc, hB, hbad, hstrict⟩ := resolveGraph hr M V hV u hy a ha
  have hreg (w) : IsRegularLocalRing (T.S.presheaf.stalk w) := (hstrict w).1
  have hn := Resolution.normal_of_regular (X := T) hreg
  let s := Resolution.compose a c
  refine ⟨T, s, hc, hn, ?_, hplaces T c s hn rfl, ?_, ⟨B, hB, hbad, hstrict⟩, ?_⟩
  · intro Z hZ
    obtain ⟨g, hg⟩ := hmod Z hZ
    exact ⟨c.f ≫ g, (Category.assoc _ _ _).trans (congrArg (c.f ≫ ·) hg)⟩
  · intro I hi
    change ∀ x, InvertibleAt (I.comap (c.f ≫ a.f)) x
    rw [Scheme.IdealSheafData.comap_comp]
    exact Resolution.invertible_pull c _ (hI I hi)
  · refine compositePolarization hx u (Resolution.compose b c) s ?_ hy hreg D hd he hp ?_
    · exact (Category.assoc _ _ _).trans (congrArg (c.f ≫ ·) hb)
    · exact fun E h => (hs E).mp (Finsupp.mem_support_iff.mp h)

-- @proof res:common | 411 | standard
/-- Two projective birational models of a normal variety admit a common
normal projective model compatible with the two maps. -/
theorem commonModel (hx : IsNormal X.S) (a : Modification W X) (b : Modification Y X) :
    ∃ (T : Variety k) (c : Modification T W) (d : Modification T Y),
      IsNormal T.S ∧ c.f ≫ a.f = d.f ≫ b.f := by
  obtain ⟨U, c, d, h, _⟩ := Resolution.graph a b
  obtain ⟨T, ν, hT, _⟩ := Resolution.normalization U
  refine ⟨T, Resolution.compose c ν, Resolution.compose d ν, hT, ?_⟩
  change (ν.f ≫ c.f) ≫ a.f = (ν.f ≫ d.f) ≫ b.f
  rw [Category.assoc, h, Category.assoc]

end BCHM
end
end
