module

public import BCHM.Session3.ValPencilRing
public import BCHM.Session2.LocalOrders
import BCHM.Session5.Centre
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! # Recovering a stalk on a normalized graph

An ample pole divisor identifies the local ring over a coordinate chart:
a regular local subring containing the base and the coordinate, dominated
by the stalk, is already the whole stalk. A valuation containing the
subring sees every section of every power of the pole divisor over the
base open. This is checked at a centre on the proper model, on either
of the two charts. Clearing denominators with the ample section gives
the desired assertion for all local functions. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session3.PencilRing
open Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {H : Divisor Y} {z : Y.F}

lemma regularOrder {x : Y.S} (h : Reg x z) (P : Prime Y) (hp : P.val ⤳ x) :
    0 ≤ (ord P z : ℝ) := by
  obtain ⟨u,rfl⟩ := h
  exact (Modification.identity Y).pull_germ_nonneg P hp u

lemma regularNear {x : Y.S} (h : Reg x z) :
    ∃ V : Y.S.Opens, x ∈ V ∧ ∀ P : Prime Y, P.val ∈ V → 0 ≤ (ord P z : ℝ) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨V,hv,s,rfl⟩ := Y.S.presheaf.exists_germ_eq a
  have : Nonempty V := ⟨_,hv⟩
  refine ⟨V,hv,fun P hp => regularOrder (x := P.val) ⟨Y.S.presheaf.germ V P.val hp s,?_⟩
    P (specializes_refl _)⟩
  exact (Y.S.algebraMap_germ_eq_germToFunctionField hp s).trans
    (Y.S.algebraMap_germ_eq_germToFunctionField hv s).symm

private lemma atCentre (hy : IsNormal Y.S) (hz : z ≠ 0)
    (he : ∀ P, H P = max (-(ord P z : ℝ)) 0)
    (x : Y.S) (hr : Reg x z ∨ Reg x z⁻¹)
    (V : ValuationSubring Y.F) (hv : z ∈ V)
    (hc : ∀ t : Y.S.presheaf.stalk x, algebraMap _ Y.S.functionField t ∈ V)
    {U : Y.S.Opens} (hu : x ∈ U) {m : ℕ} {s : Y.F} (hs : IsSection H U m s) : s ∈ V := by
  by_cases hn : s = 0
  · exact hn ▸ V.zero_mem
  have hs' := (unroundedSectionTest _ _ _ _ hn).mp hs
  rcases hr with h|h
  · have hreg : Reg x s := by
      apply regOfLocal hy
      refine .inr fun P hp => ?_
      have hh := hs' P (hp.mem_open U.isOpen hu)
      simpa [he P,max_eq_right (neg_nonpos.mpr (regularOrder h P hp))] using hh
    obtain ⟨t,rfl⟩ := hreg
    exact hc t
  have hreg : Reg x (s / z^m) := by
    apply regOfLocal hy
    refine .inr fun P hp => ?_
    have hh := hs' P (hp.mem_open U.isOpen hu)
    have hz' : 0 ≤ -(ord P z : ℝ) := by simpa [ord] using regularOrder h P hp
    rw [he,max_eq_left hz'] at hh
    simpa [ord,Scheme.ord_div _ hn (pow_ne_zero m hz),sub_eq_add_neg] using hh
  obtain ⟨t,ht⟩ := hreg
  have h := V.mul_mem _ _ (hc t) (V.toSubring.pow_mem hv m)
  rwa [ht,div_mul_cancel₀ _ (pow_ne_zero m hz)] at h

private lemma memberSection (a : Modification Y X) (hy : IsNormal Y.S) (hz : z ≠ 0)
    (he : ∀ P, H P = max (-(ord P z : ℝ)) 0) (hr : ∀ x, Reg x z ∨ Reg x z⁻¹)
    (y : Y.S) (A : Subring Y.F) [IsIntegrallyClosedIn A Y.F]
    (hA : ∀ r : X.S.presheaf.stalk (a.f y), a.pull (algebraMap _ X.S.functionField r) ∈ A)
    (hAz : z ∈ A) (U : X.S.affineOpens) (hyU : a.f y ∈ U.1)
    {m : ℕ} {s : Y.F} (hs : IsSection H (a.f ⁻¹ᵁ U.1) m s) : s ∈ A := by
  by_contra h
  obtain ⟨V,hv,hs'⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have : Nonempty (a.f ⁻¹ᵁ U.1) := ⟨y,hyU⟩
  obtain ⟨x,hx,hc⟩ := Residues.centre a.f U (RingHom.id Y.S.functionField) V (by
    intro c
    apply hv
    rw [RingHom.id_apply,← Y.S.algebraMap_germ_eq_germToFunctionField
      (show y ∈ a.f ⁻¹ᵁ U.1 from hyU),← a.f.germ_stalkMap_apply U.1 y hyU,a.pull_stalk]
    exact hA _)
  exact hs' (atCentre hy hz he x (hr x) V (hv hAz) hc hx hs)

private lemma generateAtPrime {s : Y.F} (hs : s ≠ 0) (m : ℕ) (P : Prime Y)
    (h : (ord P s : ℝ) + m * H P = 0) : GeneratesAt H m s P.val := by
  let S := ((finiteOrderSupport s).toFinset ∪ H.support).erase P
  let V : Y.S.Opens := ⟨⋂ Q ∈ S, Q.locusᶜ,
    isOpen_biInter_finset (fun Q _ => isClosed_closure.isOpen_compl)⟩
  have hv : P.val ∈ V := by
    refine Set.mem_iInter₂.mpr fun Q hQ hsp => ?_
    have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hsp)
    have hlt := lt_of_le_not_ge hle (fun hge => (Finset.mem_erase.mp hQ).1
      (Subtype.ext ((Scheme.le_iff_specializes.mp hle).antisymm (Scheme.le_iff_specializes.mp hge)).eq))
    have hco := Order.coheight_add_one_le hlt
    rw [P.property,Q.property] at hco
    norm_num at hco
  refine ⟨hs,V,hv,fun Q hQ => ?_⟩
  by_cases he : Q = P
  · exact he ▸ h
  have hn : Q ∉ S := fun h' => Set.mem_iInter₂.mp hQ Q h' (subset_closure (Set.mem_singleton _))
  have hm : ord Q s = 0 ∧ H Q = 0 := by
    simpa [S,he,Finsupp.mem_support_iff,Function.support] using hn
  simp [hm.1,hm.2]

private lemma clear {m : ℕ} {f : Y.F} {U V : Y.S.Opens} [Nonempty V] (hf : f ≠ 0)
    (hs : IsSection H U m f)
    (hg : ∀ y, y ∈ V ↔ y ∈ U ∧ GeneratesAt H m f y)
    (g : Γ(Y.S,V)) : ∃ N : ℕ,
    IsSection H U (N*m) (Y.S.germToFunctionField V g * f^N) := by
  let r := Y.S.germToFunctionField V g
  by_cases hn : r = 0
  · exact ⟨0,.inl (by change r * _ = _; rw [hn,zero_mul])⟩
  let S := ((finiteOrderSupport r).toFinset).filter fun P => P.val ∈ U ∧ ord P r < 0
  have hc (P : Prime Y) (hp : P ∈ S) :
      ∃ n : ℕ, ∀ N ≥ n, 0 ≤ (ord P r : ℝ) + N * ((ord P f : ℝ) + m * H P) := by
    obtain ⟨_,hU,hr⟩ := Finset.mem_filter.mp hp
    have hpos : 0 < (ord P f : ℝ) + m * H P := by
      apply lt_of_le_of_ne ((unroundedSectionTest _ _ _ _ hf).mp hs P hU)
      intro he
      have hv := (hg P.val).mpr ⟨hU,generateAtPrime hf m P he.symm⟩
      have hi : Reg P.val r := ⟨_,Y.S.algebraMap_germ_eq_germToFunctionField hv g⟩
      exact (show (ord P r : ℝ) < 0 by exact_mod_cast hr).not_ge
        (regularOrder hi P (specializes_refl _))
    obtain ⟨n,h⟩ := exists_nat_gt (-(ord P r : ℝ) / ((ord P f : ℝ) + m * H P))
    refine ⟨n,fun N hN => ?_⟩
    have h' := (div_lt_iff₀ hpos).mp (h.trans_le (Nat.cast_le.mpr hN))
    linarith
  choose! n hn' using hc
  let N := S.sup n
  refine ⟨N,(unroundedSectionTest _ _ _ _ (mul_ne_zero hn (pow_ne_zero _ hf))).mpr ?_⟩
  intro P hp
  have h : 0 ≤ (ord P r : ℝ) + N * ((ord P f : ℝ) + m * H P) := by
    by_cases hP : ord P r < 0
    · have hm : P ∈ S := Finset.mem_filter.mpr
        ⟨(finiteOrderSupport r).mem_toFinset.mpr hP.ne,hp,hP⟩
      exact hn' P hm N (Finset.le_sup hm)
    exact add_nonneg (Int.cast_nonneg (not_lt.mp hP))
      (mul_nonneg (Nat.cast_nonneg _) ((unroundedSectionTest _ _ _ _ hf).mp hs P hp))
  change 0 ≤ (ord P (r*f^N) : ℝ) + _
  rw [ord,Scheme.ord_mul hn (pow_ne_zero _ hf),Scheme.ord_pow]
  push_cast
  unfold ord at h
  linarith


section Stalk

variable {y : Y.S} {A : Type u} [CommRing A]

private lemma containsStalk (j : A →+* Y.S.presheaf.stalk y) [IsLocalHom j]
    {V : Y.S.Opens} [Nonempty V] (hv : y ∈ V) (hV : IsAffineOpen V)
    (hc : ∀ g : Γ(Y.S,V), Y.S.germToFunctionField V g ∈
      ((algebraMap _ Y.S.functionField).comp j).range) : Function.Surjective j := by
  let γ := (Y.S.presheaf.germ V y hv).hom
  have hg (g : Γ(Y.S,V)) : ∃ b : A, j b = γ g := by
    obtain ⟨b,hb⟩ := hc g
    exact ⟨b,FaithfulSMul.algebraMap_injective _ Y.S.functionField
      (hb.trans (Y.S.algebraMap_germ_eq_germToFunctionField hv g).symm)⟩
  let T := (hV.primeIdealOf ⟨y,hv⟩).asIdeal.primeCompl
  let : Algebra Γ(Y.S,V) (Y.S.presheaf.stalk y) := γ.toAlgebra
  have : IsLocalization T (Y.S.presheaf.stalk y) := hV.isLocalization_stalk ⟨y,hv⟩
  intro r
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj T r
  change r * γ b.val = γ a at h
  obtain ⟨x,hx⟩ := hg a
  obtain ⟨z,hz⟩ := hg b.val
  have hu : IsUnit (j z) := by
    rw [hz]
    exact IsLocalization.map_units (Y.S.presheaf.stalk y) b
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp (IsLocalHom.map_nonunit (f := j) z hu)
  refine ⟨x*d,?_⟩
  rw [map_mul,hx,← h,← hz,mul_assoc,← map_mul,hd,map_one,mul_one]

set_option maxHeartbeats 1000000 in
theorem graphStalk (a : Modification Y X) (hy : IsNormal Y.S) (hz : z ≠ 0)
    (he : ∀ P, H P = max (-(ord P z : ℝ)) 0) (ha : AmpleCartier a.f H)
    (hr : ∀ x, Reg x z ∨ Reg x z⁻¹) (hz' : Reg y z) [IsRegularLocalRing A]
    (j : A →+* Y.S.presheaf.stalk y) (hj : IsLocalHom j) (hi : Function.Injective j)
    (hrange : ∀ r, a.f.stalkMap y r ∈ j.range)
    (hjz : z ∈ ((algebraMap _ Y.S.functionField).comp j).range) : Function.Surjective j := by
  let φ := (algebraMap _ Y.S.functionField).comp j
  have hφ : Function.Injective φ := (FaithfulSMul.algebraMap_injective _ _).comp hi
  have hA (r : X.S.presheaf.stalk (a.f y)) :
      a.pull (algebraMap _ X.S.functionField r) ∈ φ.range := by
    obtain ⟨t,ht⟩ := hrange r
    exact ⟨t,by rw [RingHom.comp_apply,ht,a.pull_stalk]⟩
  have : IsDomain A := IsRegularLocalRing.isDomain A
  have := IsRegularLocalRing.uniqueFactorizationMonoid A
  let e : A ≃+* φ.range := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hφ)
  have : IsIntegrallyClosed φ.range := IsIntegrallyClosed.of_equiv e
  have : IsFractionRing φ.range Y.S.functionField := by
    refine IsFractionRing.of_field _ _ fun g => ?_
    obtain ⟨f,rfl⟩ := a.pull.surjective g
    obtain ⟨r,s,_,hr⟩ := IsFractionRing.div_surjective (X.S.presheaf.stalk (a.f y)) f
    exact ⟨⟨_,hA r⟩,⟨_,hA s⟩,by rw [← hr,map_div₀]; rfl⟩
  obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a.f y))
  obtain ⟨m,f,V,_,hf,hv,hV,hg⟩ := ha.2 ⟨U,hU⟩ y hu
  have : Nonempty V := ⟨_,hv⟩
  have hsec := fun {n : ℕ} {s : Y.F} (h : IsSection H (a.f ⁻¹ᵁ U) n s) =>
    memberSection a hy hz he hr y φ.range hA hjz ⟨U,hU⟩ hu h
  obtain ⟨hf0,W,hw,hord⟩ := ((hg y).mp hv).2
  obtain ⟨B,hb,hb'⟩ := regularNear hz'
  obtain ⟨t,ht,het⟩ := Session1.germ_unit_of_order_zero hy (V := W ⊓ B) ⟨hw,hb⟩ f hf0 (by
    intro P hp
    have h := hord P hp.1
    simpa [he P,max_eq_right (neg_nonpos.mpr (hb' P hp.2))] using h)
  obtain ⟨b,hb⟩ := hsec hf
  have hu : IsUnit b := by
    have hbt : j b = t := FaithfulSMul.algebraMap_injective _ Y.S.functionField
      (hb.trans het.symm)
    exact IsLocalHom.map_nonunit (f := j) b (by rwa [hbt])
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hu
  have hfd : f * φ d = 1 := by rw [← hb,← map_mul,hd,map_one]
  apply containsStalk j hv hV
  intro g
  obtain ⟨N,hN⟩ := clear hf0 hf hg g
  obtain ⟨c,hc⟩ := hsec hN
  refine ⟨c * d^N,?_⟩
  change φ _ = _
  rw [map_mul,map_pow,hc,mul_assoc,← mul_pow,hfd,one_pow,mul_one]

end Stalk
end BCHM.Session3.PencilRing
end
