module

public import BCHM.Session2.FoundationsPowers
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Noetherian

/-! Pass the bound for affine Frobenius powers to arbitrary opens by localization and gluing. -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Foundations

variable {X Y : Scheme.{u}} {f : Y ⟶ X}

private theorem geoSurjective
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Bijective (fun g : Spec (CommRingCat.of K) ⟶ Y => g ≫ f)) :
    Surjective f := by
  rw [surjective_iff]
  intro x
  let K := X.residueField x
  let L := AlgebraicClosure K
  let y := Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ X.fromSpecResidueField x
  obtain ⟨g, hg⟩ := (hb L).2 y
  let t : Spec (.of L) := IsLocalRing.closedPoint L
  refine ⟨g t, ?_⟩
  change (g ≫ f) t = x
  change g ≫ f = y at hg
  rw [hg]
  exact Scheme.fromSpecResidueField_apply x _

private theorem geoAffine [IsFinite f]
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Bijective (fun g : Spec (CommRingCat.of K) ⟶ Y => g ≫ f))
    {U : X.Opens} (hU : IsAffineOpen U) (K : Type u) [Field K] [IsAlgClosed K] :
    Function.Bijective (fun g : Γ(Y, f ⁻¹ᵁ U) →+* K => g.comp (f.app U).hom) := by
  let hV := hU.preimage f
  have he : Spec.map (f.app U) ≫ hU.fromSpec = hV.fromSpec ≫ f := by
    rw [Scheme.Hom.app_eq_appLE]
    exact IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl
  have hcomp (a : Γ(Y, f ⁻¹ᵁ U) →+* K) :
      (Spec.map (CommRingCat.ofHom a) ≫ hV.fromSpec) ≫ f =
      Spec.map (CommRingCat.ofHom (a.comp (f.app U).hom)) ≫ hU.fromSpec := by
    rw [Category.assoc, ← he, ← Category.assoc, ← Spec.map_comp]
    rfl
  constructor
  · intro a b hab
    have h := (hb K).1 (show (Spec.map (CommRingCat.ofHom a) ≫ hV.fromSpec) ≫ f =
        (Spec.map (CommRingCat.ofHom b) ≫ hV.fromSpec) ≫ f by
      rw [hcomp, hcomp]
      exact congrArg (fun c => Spec.map (CommRingCat.ofHom c) ≫ hU.fromSpec) hab)
    rw [cancel_mono] at h
    exact congrArg (fun g => g.unop.hom) (Scheme.Spec.map_injective h)
  · intro a
    obtain ⟨g,hg⟩ := (hb K).2 (Spec.map (CommRingCat.ofHom a) ≫ hU.fromSpec)
    change g ≫ f = Spec.map (CommRingCat.ofHom a) ≫ hU.fromSpec at hg
    have hr : Set.range g ⊆ Set.range hV.fromSpec := by
      rw [hV.range_fromSpec]
      rintro _ ⟨t,rfl⟩
      change (g ≫ f) t ∈ U
      rw [hg]
      change hU.fromSpec _ ∈ (U : Set X)
      rw [← hU.range_fromSpec]
      exact Set.mem_range_self _
    obtain ⟨b,hb⟩ := Scheme.Spec.map_surjective (IsOpenImmersion.lift hV.fromSpec g hr)
    refine ⟨b.unop.hom, ?_⟩
    have h : Spec.map (CommRingCat.ofHom (b.unop.hom.comp (f.app U).hom)) ≫ hU.fromSpec =
        Spec.map (CommRingCat.ofHom a) ≫ hU.fromSpec := by
      rw [← hcomp]
      change (Scheme.Spec.map b ≫ hV.fromSpec) ≫ f = _
      rw [hb, IsOpenImmersion.lift_fac, hg]
    rw [cancel_mono] at h
    exact congrArg (fun g => g.unop.hom) (Scheme.Spec.map_injective h)

private theorem localPower {A B A' B' : Type u}
    [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra A A'] [Algebra B B'] (φ : A →+* B) (ψ : A' →+* B')
    (h : ∀ x, ψ (algebraMap A A' x) = algebraMap B B' (φ x))
    (q : ℕ) (hq : ∀ b, ∃ a, φ a = b^q)
    (r : A) [IsLocalization.Away r A'] [IsLocalization.Away (φ r) B'] (b : B') :
    ∃ a, ψ a = b^q := by
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj (φ r) b
  obtain ⟨a, ha⟩ := hq c
  have hu := ((IsLocalization.Away.algebraMap_isUnit (S := A') r).pow n).pow q
  let d := ↑(hu.unit⁻¹) * algebraMap A A' a
  have hd : ((algebraMap A A' r)^n)^q * d = algebraMap A A' a := by
    simp [d, ← mul_assoc]
  refine ⟨d, ?_⟩
  apply (hu.map ψ).mul_left_cancel
  rw [← map_mul, hd, h, ha, map_pow, ← hc, mul_pow, map_pow, map_pow, h]
  exact mul_comm _ _

private theorem restrictApp {V U : X.Opens} (h : V ≤ U) (a : Γ(X, U)) :
    f.app V (X.presheaf.map (homOfLE h).op a) =
      Y.presheaf.map (homOfLE (f.preimage_mono h)).op (f.app U a) := by
  rw [← CommRingCat.comp_apply, f.naturality]
  rfl

private theorem basicPower [IsFinite f] {U : X.Opens} (hU : IsAffineOpen U)
    (q : ℕ) (hq : ∀ b, ∃ a, f.app U a = b^q) (r : Γ(X, U))
    (b : Γ(Y, f ⁻¹ᵁ X.basicOpen r)) :
    ∃ a, f.app (X.basicOpen r) a = b^q := by
  have h := X.basicOpen_le r
  let := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  let := (Y.presheaf.map (homOfLE (f.preimage_mono h)).op).hom.toAlgebra
  have := hU.isLocalization_of_eq_basicOpen r (homOfLE h) rfl
  have := (hU.preimage f).isLocalization_of_eq_basicOpen (f.app U r)
    (homOfLE (f.preimage_mono h)) (f.preimage_basicOpen r)
  exact localPower (f.app U).hom (f.app (X.basicOpen r)).hom
    (fun a => restrictApp h a) q hq r b

private theorem glueRange [IsFinite f] [IsSchemeTheoreticallyDominant f]
    (V : X.Opens) (b : Γ(Y, f ⁻¹ᵁ V))
    (h : ∀ x : V, ∃ (W : X.Opens) (hw : W ≤ V), x.val ∈ W ∧
      ∃ a, f.app W a = Y.presheaf.map (homOfLE (f.preimage_mono hw)).op b) :
    ∃ a, f.app V a = b := by
  choose W hw hx a ha using h
  have hc : V ≤ iSup W := fun x h => Opens.mem_iSup.mpr ⟨⟨x,h⟩, hx _⟩
  have he {T : X.Opens} (i : V) (h : T ≤ W i) :
      f.app T (X.presheaf.map (homOfLE h).op (a i)) =
        Y.presheaf.map (homOfLE (f.preimage_mono (h.trans (hw i)))).op b := by
    rw [restrictApp, ha, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hcompat : ∀ i j, X.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (a i) =
      X.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (a j) := by
    intro i j
    apply f.app_injective _
    rw [he, he]
  obtain ⟨A, hA, _⟩ := X.sheaf.existsUnique_gluing' W V (fun i => homOfLE (hw i)) hc a hcompat
  refine ⟨A, ?_⟩
  apply Y.sheaf.eq_of_locally_eq' (fun i => f ⁻¹ᵁ W i) (f ⁻¹ᵁ V)
    (fun i => homOfLE (f.preimage_mono (hw i))) (by rw [← f.preimage_iSup]; exact f.preimage_mono hc)
  intro i
  change Y.presheaf.map (homOfLE (f.preimage_mono (hw i))).op (f.app V A) = _
  rw [← restrictApp]
  exact (congrArg (f.app (W i)) (hA i)).trans (ha i)

/-- For an integral source and target over a field of characteristic p, a finite
map bijective on geometric points has a uniform exponent on every open. -/
public theorem allOpenPowers {k : Type u} [Field k] {p : ℕ} [CharP k p] (hp : p.Prime)
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsFinite f]
    (π : X ⟶ Spec (.of k))
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Bijective (fun g : Spec (CommRingCat.of K) ⟶ Y => g ≫ f))
    {r : ℕ} (U : Fin r → X.affineOpens) (hne : ∀ i, Nonempty (U i).val)
    (hc : ∀ x : X, ∃ i, x ∈ (U i).val) :
    ∃ e : ℕ, ∀ V : X.Opens, ∀ b : Γ(Y, f ⁻¹ᵁ V), ∃ a, f.app V a = b^(p^e) := by
  have hs := geoSurjective hb
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  have h (i : Fin r) : ∃ e : ℕ, ∀ b, ∃ a, f.app (U i).val a = b^(p^e) := by
    let W := (U i).val
    have := hne i
    have : IsDomain Γ(X, W) := IsIntegral.component_integral W
    have : Nonempty (f ⁻¹ᵁ W) := by
      obtain ⟨x⟩ := hne i
      obtain ⟨y, hy⟩ := f.surjective x.val
      exact ⟨⟨y, by change f y ∈ W; rw [hy]; exact x.property⟩⟩
    have : IsDomain Γ(Y, f ⁻¹ᵁ W) := IsIntegral.component_integral _
    let s := (Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
    have : CharP Γ(X,W) p := CharP.of_ringHom_of_ne_zero s.hom p hp.ne_zero
    have : CharP Γ(Y,f ⁻¹ᵁ W) p := CharP.of_ringHom_of_ne_zero (f.app W).hom p hp.ne_zero
    have := IsLocallyNoetherian.component_noetherian (U i)
    obtain ⟨e, g, _, hg⟩ := frobeniusFactor hp (f.app W).hom
      (f.finite_app W (U i).property) (geoAffine hb (U i).property)
    exact ⟨e, fun b => ⟨g b, hg b⟩⟩
  choose d hd using h
  let e := Finset.univ.sup d
  have he (i : Fin r) (b) : ∃ a, f.app (U i).val a = b^(p^e) := by
    have hle : d i ≤ e := Finset.le_sup (f := d) (Finset.mem_univ _)
    obtain ⟨a, ha⟩ := hd i b
    refine ⟨a^(p^(e-d i)), ?_⟩
    rw [map_pow, ha, ← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
  refine ⟨e, fun V b => glueRange V _ (fun x => ?_)⟩
  obtain ⟨i, hi⟩ := hc x
  obtain ⟨s, hs, hx⟩ := (U i).property.exists_basicOpen_le x hi
  refine ⟨_, hs, hx, ?_⟩
  rw [map_pow]
  exact basicPower (U i).property _ (he i) s _

end BCHM.Foundations
end
