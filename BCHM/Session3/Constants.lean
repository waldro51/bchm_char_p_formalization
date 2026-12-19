module

public import BCHM.Session3.CharacterDescent
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! Automorphisms of a function field preserving finitely much affine data. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Session3.Descent
variable {k L : Type u} [Field k] [Field L] {K : Subfield L}
  {G : Set (L ≃+* L)}

def Large (k : Type u) [Field k] : Prop :=
  ∀ S : Finset k, ∃ x : k, ∀ P : Polynomial (Subring.closure (S : Set k)),
    P ≠ 0 → P.eval₂ (Subring.closure (S : Set k)).subtype x ≠ 0

theorem infinite_over_closure (hk : Large k) (S : Finset k) (t : Set k)
    (ht : IsTranscendenceBasis (Subring.closure (S : Set k)) ((↑) : t → k)) :
    Infinite t := by
  refine ⟨fun hf => ?_⟩
  let T := t.toFinite.toFinset
  let R := Subring.closure (S : Set k)
  let A := Algebra.adjoin R (Set.range ((↑) : t → k))
  let B := Subring.closure ((↑(S ∪ T : Finset k)) : Set k)
  have hle : A.toSubring ≤ B := by
    intro x hx
    change x ∈ Algebra.adjoin R (Set.range ((↑) : t → k)) at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨y,rfl⟩ := hy
      apply Subring.subset_closure
      exact Finset.mem_union.mpr (.inr (t.toFinite.mem_toFinset.mpr y.property))
    | algebraMap r =>
      exact (show R ≤ B from Subring.closure_mono (by
        intro z hz
        exact Finset.mem_union.mpr (.inl hz))) r.property
    | add x y _ _ hx hy => exact B.add_mem hx hy
    | mul x y _ _ hx hy => exact B.mul_mem hx hy
  let f : A →+* B := Subring.inclusion hle
  obtain ⟨x,hx⟩ := hk (S ∪ T)
  have h : IsAlgebraic A x := ht.isAlgebraic.1 x
  obtain ⟨p,hp,hv⟩ := h
  have hfi : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun z : B => z.val) e)
  refine hx (p.map f) (fun he => hp (Polynomial.map_injective f hfi
    (he.trans (Polynomial.map_zero f).symm))) ?_
  rw [Polynomial.eval₂_map]
  exact hv

open MvPolynomial in
theorem moves_constants [IsAlgClosed k] (hk : Large k) (S : Finset k) :
    ∃ y : k, ∀ B : Finset k,
      ∃ σ : k ≃+* k, (∀ a ∈ S, σ a = a) ∧ σ y ∉ B := by
  let R := Subring.closure (S : Set k)
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R k
  have ht' := infinite_over_closure hk S t ht
  let v : t → k := (↑)
  let A := Algebra.adjoin R (Set.range v)
  have : IsAlgClosure A k := IsAlgClosed.isAlgClosure_of_transcendence_basis v ht
  obtain ⟨a⟩ := (inferInstance : Nonempty t)
  refine ⟨a,fun B => ?_⟩
  have htinf : t.Infinite := Set.infinite_coe_iff.mp ht'
  obtain ⟨b,hb,hb'⟩ := htinf.exists_notMem_finset B
  let e := Equiv.swap a (⟨b,hb⟩ : t)
  let r : MvPolynomial t R ≃ₐ[R] MvPolynomial t R :=
    AlgEquiv.ofAlgHom (rename e) (rename e.symm) (by ext; simp) (by ext; simp)
  let p : A ≃ₐ[R] A := (ht.1.aevalEquiv.symm.trans r).trans ht.1.aevalEquiv
  let σ := IsAlgClosure.equivOfEquiv k k p.toRingEquiv
  have he (x : A) : σ x.val = (p x).val :=
    IsAlgClosure.equivOfEquiv_algebraMap k k p.toRingEquiv x
  refine ⟨σ,fun s hs => ?_,?_⟩
  · let z : R := ⟨s,Subring.subset_closure hs⟩
    exact (he (algebraMap R A z)).trans (congrArg Subtype.val (p.commutes z))
  · have ha : σ a.val = b := by
      have hv (i : t) : (ht.1.aevalEquiv (X i)).val = i.val := by
        change MvPolynomial.aeval v (X i) = i.val
        rw [aeval_X]
      rw [← hv a, he]
      change (ht.1.aevalEquiv (r (ht.1.aevalEquiv.symm (ht.1.aevalEquiv (X a))))).val = _
      rw [AlgEquiv.symm_apply_apply]
      change (ht.1.aevalEquiv (rename e (X a))).val = _
      rw [rename_X,hv,show e a = ⟨b,hb⟩ from Equiv.swap_apply_left ..]
    rwa [ha]

theorem expanded_of_fixed {x : L} (hx : x ∈ fixed G) : Expanded K G x :=
  ⟨PUnit,inferInstance,fun _ => x,fun _ => 1,fun _ => hx,by simp [lin]⟩

theorem expanded_of_scalar {x : L} (hx : x ∈ K) : Expanded K G x :=
  ⟨PUnit,inferInstance,fun _ => 1,fun _ => ⟨x,hx⟩,fun _ => (fixed G).one_mem,by simp [lin]⟩

theorem Expanded.add {x y : L} (hx : Expanded K G x) (hy : Expanded K G y) :
    Expanded K G (x+y) := by
  obtain ⟨ι,fi,v,a,hv,rfl⟩ := hx
  obtain ⟨κ,fk,w,b,hw,rfl⟩ := hy
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim v w,Sum.elim a b,?_,by simp [lin,Fintype.sum_sum_type]⟩
  rintro (i|l)
  · exact hv i
  · exact hw l

theorem Expanded.mul {x y : L} (hx : Expanded K G x) (hy : Expanded K G y) :
    Expanded K G (x*y) := by
  obtain ⟨ι,fi,v,a,hv,rfl⟩ := hx
  obtain ⟨κ,fk,w,b,hw,rfl⟩ := hy
  refine ⟨ι × κ,inferInstance,fun i => v i.1*w i.2,fun i => a i.1*b i.2,
    fun i => (fixed G).mul_mem (hv _) (hw _),?_⟩
  simp only [lin,Fintype.sum_prod_type,Subfield.coe_mul]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

def expansions (K : Subfield L) (G : Set (L ≃+* L)) : Subring L where
  carrier := {x | Expanded K G x}
  add_mem' := fun hx hy => Expanded.add hx hy
  mul_mem' := fun hx hy => Expanded.mul hx hy
  zero_mem' := expanded_of_scalar K.zero_mem
  one_mem' := expanded_of_scalar K.one_mem
  neg_mem' := fun {x} hx => by
    rw [← neg_one_mul x]
    exact Expanded.mul (expanded_of_scalar (K.neg_mem K.one_mem)) hx


/- Fixing the coefficients of finitely many defining equations suffices
to lift a constant-field automorphism through the entire function field. -/
open MvPolynomial in
theorem lift_to_field (j : k →+* L) (S : Finset L)
    (hg : ∀ x : L, ∃ a b : Subring.closure (Set.range j ∪ (S : Set L)), x = a.val / b.val) :
    ∃ T : Finset k, ∀ τ : k ≃+* k, (∀ a ∈ T, τ a = a) →
      ∃ σ : L ≃+* L, (∀ z : k, σ (j z) = j (τ z)) ∧ ∀ x ∈ S, σ x = x := by
  let R := MvPolynomial S k
  let ev : R →+* L := eval₂Hom j (fun i : S => i.val)
  have hle : Subring.closure (Set.range j ∪ (S : Set L)) ≤ ev.range := by
    apply Subring.closure_le.mpr
    rintro x (⟨z,rfl⟩ | h)
    · exact ⟨C z,eval₂Hom_C ..⟩
    · exact ⟨X (⟨x,h⟩ : S),eval₂Hom_X' ..⟩
  have : IsFractionRing ev.range L := IsFractionRing.of_field ev.range L fun x => by
    obtain ⟨a,b,h⟩ := hg x
    exact ⟨⟨_,hle a.property⟩,⟨_,hle b.property⟩,h⟩
  obtain ⟨F,hF⟩ := IsNoetherian.noetherian (RingHom.ker ev)
  let T := F.biUnion fun p => p.support.image p.coeff
  have respects (τ : k ≃+* k) (hτ : ∀ t ∈ T, τ t = t) :
      RingHom.ker ev ≤ RingHom.ker (ev.comp (MvPolynomial.map τ.toRingHom)) := by
    rw [← hF]
    apply Ideal.span_le.mpr
    intro p hp
    have he : MvPolynomial.map τ.toRingHom p = p := by
      ext i
      rw [coeff_map]
      by_cases hi : i ∈ p.support
      · exact hτ _ (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩)
      · rw [notMem_support_iff.mp hi,map_zero]
    apply RingHom.mem_ker.mpr
    rw [RingHom.comp_apply,he]
    exact RingHom.mem_ker.mp (hF ▸ (show p ∈ Ideal.span (F : Set R) from Ideal.subset_span hp))
  refine ⟨T,fun τ hτ => ?_⟩
  let g := ev.comp (MvPolynomial.map τ.toRingHom)
  have hker : RingHom.ker ev = RingHom.ker g := by
    refine le_antisymm (respects τ hτ) fun p hp => ?_
    have hτ' : ∀ t ∈ T, τ.symm t = t :=
      fun t ht => τ.symm_apply_eq.mpr (hτ t ht).symm
    have hz := RingHom.mem_ker.mp
      (respects τ.symm hτ' (show MvPolynomial.map τ.toRingHom p ∈ RingHom.ker ev from hp))
    rw [RingHom.comp_apply,MvPolynomial.map_leftInverse
      (f := τ.symm.toRingHom) (g := τ.toRingHom) τ.left_inv p] at hz
    exact RingHom.mem_ker.mpr hz
  let f := ev.rangeRestrict
  have hf : Function.Surjective f := ev.rangeRestrict_surjective
  let u : ev.range →+* L := f.liftOfSurjective hf ⟨g,fun p hp =>
    hker.le (show p ∈ RingHom.ker ev from RingHom.mem_ker.mpr
      (congrArg Subtype.val (RingHom.mem_ker.mp hp)))⟩
  have hu (p : R) : u (f p) = g p := RingHom.liftOfSurjective_comp_apply f hf _ _
  have hi : Function.Injective u := by
    apply (injective_iff_map_eq_zero u).mpr
    intro x hx
    obtain ⟨p,rfl⟩ := hf x
    rw [hu] at hx
    exact Subtype.ext (RingHom.mem_ker.mp (hker.ge (RingHom.mem_ker.mpr hx : p ∈ RingHom.ker g)))
  let σ : L →+* L := IsFractionRing.lift hi
  have hσ (p : R) : σ (ev p) = g p :=
    (IsFractionRing.lift_algebraMap (K := L) hi (f p)).trans (hu p)
  have hs : Function.Surjective σ := by
    intro z
    obtain ⟨a,b,h⟩ := hg z
    obtain ⟨p,hp⟩ := hle a.property
    obtain ⟨q,hq⟩ := hle b.property
    obtain ⟨p',hp'⟩ := MvPolynomial.map_surjective (σ := S) τ.toRingHom τ.surjective p
    obtain ⟨q',hq'⟩ := MvPolynomial.map_surjective (σ := S) τ.toRingHom τ.surjective q
    refine ⟨ev p'/ev q',?_⟩
    rw [map_div₀,hσ,hσ,h,← hp,← hq]
    exact congrArg₂ (fun x y => ev x / ev y) hp' hq'
  refine ⟨RingEquiv.ofBijective σ ⟨σ.injective,hs⟩,fun t => ?_,fun x hx => ?_⟩
  · change σ (j t) = j (τ t)
    have h := hσ (C t)
    unfold g ev at h
    rw [RingHom.comp_apply,MvPolynomial.map_C,eval₂Hom_C,eval₂Hom_C] at h
    exact h
  · change σ x = x
    have h := hσ (X (⟨x,hx⟩ : S))
    unfold g ev at h
    rw [RingHom.comp_apply,MvPolynomial.map_X,eval₂Hom_X'] at h
    exact h

def lifts (j : k →+* L) (S : Finset L) : Set (L ≃+* L) :=
  {σ | (∃ τ : k ≃+* k, ∀ t, σ (j t) = j (τ t)) ∧ ∀ x ∈ S, σ x = x}

theorem moves_lifts [IsAlgClosed k] (hk : Large k) (j : k →+* L) (hj : ∀ x, j x ∈ K)
    (S : Finset L)
    (hg : ∀ x : L, ∃ a b : Subring.closure (Set.range j ∪ (S : Set L)), x = a.val / b.val) :
    Moves K (lifts j S) := by
  intro F
  let S' := S ∪ F.image (fun x => x.val)
  have hle : Subring.closure (Set.range j ∪ (S : Set L)) ≤
      Subring.closure (Set.range j ∪ (S' : Set L)) :=
    Subring.closure_mono (Set.union_subset_union Set.Subset.rfl
      (fun _ h => Finset.mem_union.mpr (.inl h)))
  obtain ⟨T,hT⟩ := lift_to_field j S' (fun x => by
    obtain ⟨a,b,h⟩ := hg x
    exact ⟨⟨_,hle a.property⟩,⟨_,hle b.property⟩,h⟩)
  obtain ⟨y,hy⟩ := moves_constants hk T
  refine ⟨⟨j y,hj _⟩,fun B => ?_⟩
  have hf := B.finite_toSet.preimage j.injective.injOn
  obtain ⟨τ,hτ,hb⟩ := hy hf.toFinset
  obtain ⟨σ,hσ,hs⟩ := hT τ hτ
  refine ⟨σ,⟨⟨τ,hσ⟩,fun x hx => hs x (Finset.mem_union.mpr (.inl hx))⟩,
    fun a ha => hs _ (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨a,ha,rfl⟩))),?_⟩
  change σ (j y) ∉ B
  rw [hσ]
  exact fun h => hb (hf.mem_toFinset.mpr h)

end BCHM.Session3.Descent
end

