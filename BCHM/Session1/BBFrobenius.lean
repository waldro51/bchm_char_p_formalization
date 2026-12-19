module

public import BCHM.Types.BendBreak
public import BCHM.Session1.RealDegree
import BCHM.Session1.BBDifferential
import Mathlib.FieldTheory.Perfect
import StacksFrontier.AlgebraicGeometry.Variety.Frobenius.Absolute
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective

/-! A Frobenius-twisted source for curves in the regular locus.
The underlying scheme is unchanged. Its structural map is composed
with Frobenius on the ground field. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Stacks.Frobenius
open scoped Classical
universe u
namespace BCHM.BB
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} (p : ℕ)
    [Fact p.Prime] [CharP k p]

private def frob (Y : Variety k) : Y.S ⟶ Y.S :=
  absoluteFrobenius Y.S p (isInCharacteristic_of_over (Over.mk Y.toSpec))

omit [IsAlgClosed k] in
private theorem frobStalk (Y : Variety k) (x : Y.S) (a : Y.S.presheaf.stalk x) :
    (frob p Y).stalkMap x a = a ^ p := by
  obtain ⟨U, hx, s, rfl⟩ := Y.S.presheaf.exists_germ_eq a
  have he := Scheme.Hom.germ_stalkMap_apply (frob p Y) U x hx s
  unfold frob at he
  rw [absoluteFrobenius_app_apply] at he
  simp only [absoluteFrobenius_apply, absoluteFrobenius_preimage] at he
  exact he.trans (map_pow (Y.S.presheaf.germ U x hx).hom s p)

omit [IsAlgClosed k] in
private theorem frobBase (Y : Variety k) :
    frob p Y ≫ Y.toSpec = Y.toSpec ≫ Spec.map (CommRingCat.ofHom (frobenius k p)) := by
  apply ext_to_Spec
  change (Scheme.ΓSpecIso (.of k)).inv ≫ (frob p Y ≫ Y.toSpec).appTop =
    (Scheme.ΓSpecIso (.of k)).inv ≫ (Y.toSpec ≫ Spec.map (CommRingCat.ofHom (frobenius k p))).appTop
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  ext a
  let c := (Scheme.ΓSpecIso (.of k)).inv
  change (frob p Y).appTop (Y.toSpec.appTop (c a)) = Y.toSpec.appTop (c (a ^ p))
  rw [map_pow, map_pow]
  exact absoluteFrobenius_app_apply _ _ _ _ _

private theorem frobProjective (C : Curve X) :
    IsHProjective (frob p C.T ≫ C.T.toSpec) := by
  let α := CommRingCat.ofHom (frobenius k p)
  have : IsIso α := (ConcreteCategory.isIso_iff_bijective _).mpr (frobeniusEquiv k p).bijective
  exact IsProjectiveMorphism.of_iso (Iso.refl _) (asIso (Spec.map α))
    ((Category.id_comp _).trans (frobBase p C.T)) C.proper

private abbrev twisted (C : Curve X) : Curve X :=
  { T :=
      { S := C.T.S
        toSpec := frob p C.T ≫ C.T.toSpec
        quasiProjective := IsProjectiveMorphism.isHQuasiProjective (frobProjective p C) }
    normal := C.normal
    dim := C.dim
    proper := frobProjective p C
    f := frob p C.T ≫ C.f
    overK := by rw [Category.assoc, C.overK]
    nonconstant := C.nonconstant }

private theorem twistScalar (C : Curve X) (c : k) :
    @algebraMap k C.T.F _ _ C.T.scalars (frobeniusEquiv k p c) =
      @algebraMap k C.T.F _ _ (twisted p C).T.scalars c := by
  let i := (Scheme.ΓSpecIso (.of k)).inv
  change C.T.S.germToFunctionField ⊤ (C.T.toSpec.appTop (i (c ^ p))) =
    C.T.S.germToFunctionField ⊤ ((frob p C.T ≫ C.T.toSpec).appTop (i c))
  rw [map_pow, map_pow, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact congrArg (C.T.S.germToFunctionField ⊤) (absoluteFrobenius_app_apply _ _ _ _ _).symm

private theorem twistGenus (C : Curve X) (J : Divisor C.T) :
    hZero (X := (twisted p C).T) J = hZero J :=
  @finrankSpanTwist k k C.T.F _ _ _ (twisted p C).T.scalars C.T.scalars
    (frobeniusEquiv k p) (twistScalar p C) {t : C.T.F | IsSection J ⊤ 1 t}

private theorem twistCanonical (C : Curve X) (J : Divisor C.T) (hj : IsCanonical J) :
    IsCanonical (X := (twisted p C).T) J := by
  obtain ⟨n, hd, ω, hω, h⟩ := hj
  have hc (a : k) : @algebraMap k C.T.F _ _ (twisted p C).T.scalars ((frobeniusEquiv k p).symm a) =
      @algebraMap k C.T.F _ _ C.T.scalars a := by
    rw [← twistScalar p C, RingEquiv.apply_symm_apply]
  obtain ⟨φ, hi, he⟩ := @wedgeTwist k k C.T.F _ _ _ C.T.scalars (twisted p C).T.scalars
    (frobeniusEquiv k p).symm hc n
  refine ⟨n, hd, φ ω, fun hz => hω (hi (hz.trans (map_zero φ).symm)), fun P => ?_⟩
  obtain ⟨m, hm, hleast⟩ := h P
  refine ⟨m, hm, ?_⟩
  convert hleast using 1
  ext z
  constructor
  · rintro ⟨t,f,ht,hf,hg,rfl⟩
    refine ⟨t,f,ht,hf,hi ?_,rfl⟩
    exact (he t).trans (hg.trans (map_smul φ (show C.T.F from f) ω).symm)
  · rintro ⟨t,f,ht,hf,hg,rfl⟩
    exact ⟨t,f,ht,hf,(he t).symm.trans ((congrArg φ hg).trans (map_smul φ f ω)),rfl⟩

private theorem twistFunction (C : Curve X) {s : X.F} {t : C.T.F}
    (hf : RestrictsFunction C.f s t) : RestrictsFunction (twisted p C).f s (t^p) := by
  obtain ⟨a, ha, rfl⟩ := hf
  refine ⟨a, ha, ?_⟩
  change (frob p C.T ≫ C.f).stalkMap (genericPoint C.T.S) a = _
  rw [Scheme.Hom.stalkMap_comp]
  exact frobStalk p C.T _ _

private theorem twistRestriction (C : Curve X) (H : Divisor X) (D : Divisor C.T)
    (hd : RestrictsCartier C.f H D) :
    RestrictsCartier (twisted p C).f H (p • D) := by
  have hc := (Session1.restrict_nat hd p).2.1
  obtain ⟨hH, _, t, r, ht, hr, he⟩ := hd
  refine ⟨hH, hc, t, r^p, ht, pow_ne_zero _ hr, fun P => ?_⟩
  obtain ⟨a,b,ha,hb,hb0,hP⟩ := he P
  refine ⟨a,b^p,ha,twistFunction p C hb,pow_ne_zero _ hb0,?_⟩
  change (p • D : Divisor C.T) P = (ord (X := C.T) P (r^p*b^p) : ℝ)
  rw [← mul_pow]
  simp [Finsupp.smul_apply, nsmul_eq_mul, hP, ord]

private theorem twistCanonicalDegree (C : Curve X) (K : Divisor X) (d : ℝ)
    (hk : CanonicalDegree C K d) : CanonicalDegree (twisted p C) K (p*d) := by
  obtain ⟨hK, hs, t, D, ht, rfl, he⟩ := hk
  refine ⟨hK, hs, t, (p • D : Divisor C.T), ht, ?_, fun P => ?_⟩
  · exact (show Session1.total C.T (p • D) = p * Session1.total C.T D by
      rw [map_nsmul, nsmul_eq_mul]).symm
  obtain ⟨a,b,ha,hb,hb0,hP⟩ := he P
  exact ⟨a,b^p,ha,twistFunction p C hb,pow_ne_zero _ hb0,by
    change (p • D : Divisor C.T) P = (ord (X := C.T) P (b^p) : ℝ)
    simp [Finsupp.smul_apply, nsmul_eq_mul, hP, ord]⟩

theorem singleFrobenius (hx : IsNormal X.S) (C : Curve X) (K H : Divisor X) (d : ℝ)
    (hk : CanonicalDegree C K d) (hc : Cartier H) (J : Divisor C.T) (hj : IsCanonical J) :
    ∃ (R : Curve X) (J' : Divisor R.T), IsCanonical J' ∧ hZero J' = hZero J ∧
      CanonicalDegree R K (p*d) ∧ degree R H = p * degree C H := by
  refine ⟨twisted p C, J, twistCanonical p C J hj, twistGenus p C J,
    twistCanonicalDegree p C K d hk, ?_⟩
  obtain ⟨D,hd⟩ := Session1.restrictCartier_exists hx C.f hc
  rw [(degreeRestriction C H (Session1.realCartier hc) hx).2 D
      ⟨1, fun _ => 1, fun _ => H, fun _ => D, fun _ => hd, by simp, by simp⟩,
    (degreeRestriction (twisted p C) H (Session1.realCartier hc) hx).2 (p • D)
      ⟨1, fun _ => 1, fun _ => H, fun _ => p • D, fun _ => twistRestriction p C H D hd,
        by simp, by simp only [Finset.univ_unique, Finset.sum_singleton]; exact (one_smul ℝ _).symm⟩]
  exact (show Session1.total C.T (p • D) = p * Session1.total C.T D by
    rw [map_nsmul, nsmul_eq_mul])

end BCHM.BB
