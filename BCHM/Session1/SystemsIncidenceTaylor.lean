module

public import BCHM.Session1.SystemsIncidenceSNC
import BCHM.Session3.ParameterForms
import BCHM.Session5.FieldParameters
import BCHM.Session4.FibreDimensions
import BCHM.Session1.Restriction
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Taylor coefficients transverse to the boundary strata.
The derivative in the new direction annihilates every base parameter.
Iteration up to the degree is valid since that degree is below the characteristic. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
open NV.ScalarExtension
variable {k : Type u} [Field k] {X : Variety k} {n p : ℕ}

section
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra k R]

private theorem diff_power (δ : Derivation k R R) (I : Ideal R) {x : R}
    (h : x ∈ I^(n+1)) : δ x ∈ I^n := by
  induction n generalizing x with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ n ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ ha) ?_
      rw [pow_succ,mul_comm b]
      exact Submodule.mul_mem_mul (ih ha) hb
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy

private theorem diff_map (δ : Derivation k R R) (f : S →+* R)
    (hz : ∀ a, δ (f a) = 0) (I : Ideal S) {x : R}
    (h : x ∈ Ideal.map f I) : δ x ∈ Ideal.map f I := by
  change x ∈ Submodule.span R (f '' (I : Set S)) at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,_,rfl⟩ := h
    rw [hz]
    exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | smul a b hb h =>
    rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ hb)

private theorem diff_sum_power (δ : Derivation k R R) (f : S →+* R)
    (hz : ∀ a, δ (f a) = 0) (J : Ideal S) (I : Ideal R) {x : R}
    (h : x ∈ Ideal.map f J + I^(n+1)) : δ x ∈ Ideal.map f J + I^n := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  exact Submodule.add_mem_sup (diff_map δ f hz J ha) (diff_power δ I hb)

private theorem taylor (δ : Derivation k R R) (f : S →+* R)
    (hz : ∀ a, δ (f a) = 0) {y : R} (hy : δ y = 1)
    (a : Fin (n+1) → S) :
    δ (∑ i, f (a i) * y^i.val) =
      ∑ i : Fin n, f ((i.val+1 : ℕ) • a i.succ) * y^i.val := by
  rw [Fin.sum_univ_succ,map_add,map_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,hz,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz,hz,smul_zero,add_zero,Derivation.leibniz_pow,hy,Fin.val_succ,
    Nat.add_sub_cancel]
  simp only [nsmul_eq_mul,smul_eq_mul,mul_one,map_mul,map_natCast]
  ring

variable [IsLocalRing R] [IsLocalRing S] [CharP k p]

theorem detects_coefficients (δ : Derivation k R R) (f : S →+* R) [IsLocalHom f]
    (hz : ∀ a, δ (f a) = 0) {y : R} (hy : δ y = 1)
    (hn : n < p) (a : Fin (n+1) → S)
    (h : (∑ i, f (a i) * y^i.val) ∈
      Ideal.map f (maximalIdeal S) + maximalIdeal R ^ (n+1)) :
    ∀ i, f (a i) ∈ maximalIdeal R := by
  have hm : Ideal.map f (maximalIdeal S) ≤ maximalIdeal R := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact fun hu => hx ((isUnit_map_iff f _).mp hu)
  have bound (m : ℕ) : Ideal.map f (maximalIdeal S) + maximalIdeal R ^ (m+1) ≤ maximalIdeal R :=
    sup_le hm (Ideal.pow_le_self (Nat.succ_ne_zero _))
  induction n with
  | zero =>
    intro i
    rw [show i = 0 from Fin.ext (by simp)]
    simpa using bound 0 h
  | succ n ih =>
    have hh := diff_sum_power δ f hz (maximalIdeal S) (maximalIdeal R) h
    rw [taylor δ f hz hy] at hh
    have ht (i : Fin (n+1)) : f (a i.succ) ∈ maximalIdeal R := by
      have hi := ih (by omega) (fun j => (j.val+1:ℕ) • a j.succ) hh
      have ha : ((i.val+1 : ℕ) : k) ≠ 0 := fun he =>
        (not_le.mpr (show i.val+1 < p by omega))
          (Nat.le_of_dvd (Nat.succ_pos _) ((CharP.cast_eq_zero_iff k p _).mp he))
      have hu : IsUnit ((i.val+1 : ℕ) : R) :=
        by simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr ha).map (algebraMap k R)
      intro hunit
      apply hi i
      rw [map_nsmul,nsmul_eq_mul]
      exact hu.mul hunit
    intro i
    refine Fin.cases ?_ ht i
    have hsum := bound (n+1) h
    rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one] at hsum
    exact ((maximalIdeal R).add_mem_iff_left ((maximalIdeal R).sum_mem fun j _ =>
      Ideal.mul_mem_right _ _ (ht j))).mp hsum

end


theorem coordinate_derivative [PerfectField k] (X : Variety k) (y : (line X).S)
    (h : ∃ (r : ℕ) (t : Fin r → X.S.presheaf.stalk (proj X y)),
      ringKrullDim (X.S.presheaf.stalk (proj X y)) = r ∧
      Ideal.span (Set.range t) = maximalIdeal _) :
    letI := (line X).stalkScalars y
    ∃ δ : Derivation k ((line X).S.presheaf.stalk y) ((line X).S.presheaf.stalk y),
      δ (coordAt X y) = 1 ∧ ∀ a, δ ((proj X).stalkMap y a) = 0 := by
  obtain ⟨r,t,hr,ht⟩ := h
  obtain ⟨d,hd⟩ := Session4.dimensionNatural X
  obtain ⟨s,j,hj,hs⟩ := X.parameters _ hd t hr ht
  have hd' : topologicalKrullDim (line X).S = ↑(d+1) := by rw [lineDim,hd]; simp
  let := X.stalkScalars (proj X y)
  let := (line X).stalkScalars y
  let R := (line X).S.presheaf.stalk y
  let u := liftParams X y s
  have hu := lifted_differentials X y s hs
  have hl := independentFrame y hd' u hu
  let b := Module.Basis.mk hl hu.ge
  let L := b.coord 0
  have hL (i : Fin (d+1)) :
      L (KaehlerDifferential.D k R (u i)) = if i = 0 then 1 else 0 := by
    rw [show KaehlerDifferential.D k R (u i) = b i from (Module.Basis.mk_apply hl hu.ge _).symm]
    exact b.repr_self_apply _ _
  refine ⟨L.compDer (KaehlerDifferential.D k R),?_,fun a => ?_⟩
  · change L (KaehlerDifferential.D k R (coordAt X y)) = 1
    simpa [u,liftParams] using hL 0
  · have hspan := derivative_span (k := k) (L := k) ((proj X).stalkMap y).hom
      (fun a => stalk_constants X y a) s hs a
    have hz : Submodule.span R
        (Set.range fun i => KaehlerDifferential.D k R ((proj X).stalkMap y (s i))) ≤
        LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (by simpa [u,liftParams] using hL i.succ)
    exact LinearMap.mem_ker.mp (hz hspan)


variable {R : Divisor X} {y : (line X).S}

/-- Along a boundary stratum the chosen local equations are all in
the extended base maximal ideal, independently of their unit factors. -/
private theorem boundary_mem [IsNormal (line X).S] (hx : IsNormal X.S)
    (hR : ∀ x, SNCAt R x) (P : Prime (line X)) (hp : pullLinear R P = 1)
    (hy : y ∈ P.locus) {v : (line X).S.presheaf.stalk y}
    (hv : LocalEquation P.divisor y
      (algebraMap ((line X).S.presheaf.stalk y) (line X).S.functionField v)) :
    v ∈ Ideal.map ((proj X).stalkMap y).hom
      (maximalIdeal (X.S.presheaf.stalk (proj X y))) := by
  let E : Through (pullLinear R) y := ⟨P,hp.trans_ne one_ne_zero,hy⟩
  obtain ⟨Q,hq⟩ := through_proj R y E
  obtain ⟨_,r,t,_,ht,j,_,he⟩ := hR (proj X y)
  have hn : t (j Q) ∈ maximalIdeal _ := by
    rw [← ht]
    exact Ideal.subset_span (Set.mem_range_self _)
  have hl := push_parameter hx (y := y) (P := P) hq (he Q)
  obtain ⟨u,_,hu⟩ := Session1.ratio_unit inferInstance hv hl
  have heq : v = u * (proj X).stalkMap y (t (j Q)) := by
    obtain ⟨_,_,h0,_⟩ := hl
    apply IsFractionRing.injective _ (line X).S.functionField
    rw [map_mul,hu,div_mul_cancel₀ _ h0]
  rw [heq]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hn)

theorem order_bound [IsAlgClosed k] [CharP k p] [IsNormal (line X).S]
    (hx : IsNormal X.S) (hR : ∀ x, SNCAt R x) (hn : n < p)
    (a : Fin (n+1) → X.S.presheaf.stalk (proj X y)) (ha : ∃ i, IsUnit (a i)) :
    let B := (line X).S.presheaf.stalk y
    let I := Ideal.span {s : B | ∃ P : Prime (line X), pullLinear R P = 1 ∧ y ∈ P.locus ∧
      LocalEquation P.divisor y (algebraMap B (line X).S.functionField s)}
    (∑ i, (proj X).stalkMap y (a i) * coordAt X y ^ i.val) ∉ I + maximalIdeal B ^ (n+1) := by
  intro B I h
  have hle : I ≤ Ideal.map ((proj X).stalkMap y).hom
      (maximalIdeal (X.S.presheaf.stalk (proj X y))) := by
    refine Ideal.span_le.mpr ?_
    rintro v ⟨P,hp,hy,hv⟩
    exact boundary_mem hx hR P hp hy hv
  obtain ⟨_,r,t,hr,ht,_⟩ := hR (proj X y)
  let := (line X).stalkScalars y
  obtain ⟨δ,hy,hz⟩ := coordinate_derivative X y ⟨r,t,hr,ht⟩
  obtain ⟨i,hi⟩ := ha
  exact detects_coefficients δ ((proj X).stalkMap y).hom hz hy hn a
    ((add_le_add_left hle _) h) i (hi.map ((proj X).stalkMap y).hom)

end BCHM.Bounded.Incidence
end
