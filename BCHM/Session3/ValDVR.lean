module

public import BCHM.Session3.ValMultiplier
public import BCHM.Session3.ValLength
import Mathlib.LinearAlgebra.FreeModule.PID

/-! A discrete valuation ring with bounded Frobenius coordinates is F-finite. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry
open scoped Classical
universe u
namespace BCHM.Graphs.DiscreteRing
variable {k : Type u} [Field k] {X : Variety k} {p n : ℕ} {v : X.F → ℝ}

lemma t_ne_zero (R : DiscreteRing X v) (h : Weight X v) : R.t ≠ 0 := by
  intro he
  have ht := R.positive
  rw [he,Subring.coe_zero,h.1] at ht
  exact lt_irrefl _ ht

private lemma divides (R : DiscreteRing X v) (h : Weight X v) {a b : R.V}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : v a ≤ v b) :
    ∃ c : R.V, b = a*c ∧ v b = v a + v c := by
  have ha' : a.val ≠ 0 := fun h => ha (Subtype.ext h)
  have hb' : b.val ≠ 0 := fun h => hb (Subtype.ext h)
  have hv := h.2.2.1 _ _ ha' (div_ne_zero hb' ha')
  rw [mul_div_cancel₀ _ ha'] at hv
  refine ⟨⟨_,(R.mem (b.val/a.val)).mpr (by linarith)⟩,?_,hv⟩
  exact Subtype.ext (mul_div_cancel₀ _ ha').symm

private lemma units_iff (R : DiscreteRing X v) (h : Weight X v) (x : R.V) :
    IsUnit x ↔ R.res x ≠ 0 := by
  refine ⟨fun hu => (hu.map R.res).ne_zero, fun hx => ?_⟩
  rw [Ne,R.kernel,not_or] at hx
  obtain ⟨y,hy,_⟩ := R.divides h hx.1 (one_ne_zero : (1 : R.V) ≠ 0)
    (by rw [Subring.coe_one,h.one]; exact le_of_not_gt hx.2)
  exact isUnit_iff_dvd_one.mpr ⟨y,hy⟩

private lemma gap (R : DiscreteRing X v) (h : Weight X v) {a b : R.V}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : v a < v b) :
    v a + v R.t ≤ v b := by
  obtain ⟨c,hc,he⟩ := R.divides h ha hb hab.le
  obtain ⟨x,hx⟩ := (R.principal c).mp ((R.kernel c).mpr (Or.inr (by linarith)))
  have hx0 : x.val ≠ 0 := by
    intro hz
    rw [hc,hx,show x = 0 from Subtype.ext hz,mul_zero,mul_zero] at hb
    exact hb rfl
  have ht0 : R.t.val ≠ 0 := fun he => R.t_ne_zero h (Subtype.ext he)
  rw [he,hx,Subring.coe_mul,h.2.2.1 _ _ ht0 hx0]
  linarith [(R.mem x).mp x.property]

private lemma principal_ring (R : DiscreteRing X v) (h : Weight X v) :
    IsPrincipalIdealRing R.V := by
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]; infer_instance
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hex : ∃ n : ℕ, ∃ a ∈ I, a ≠ 0 ∧ v a < (n:ℝ) * v R.t := by
    obtain ⟨n,hn⟩ := exists_nat_gt (v x / v R.t)
    exact ⟨n,x,hx,hx0,(div_lt_iff₀ R.positive).mp hn⟩
  obtain ⟨a,ha,ha0,hlt⟩ := Nat.find_spec hex
  refine ⟨⟨a,le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha))⟩⟩
  intro b hb
  rw [Ideal.mem_span_singleton]
  by_cases hb0 : b = 0
  · rw [hb0]; exact dvd_zero _
  have hle : v a ≤ v b := by
    by_contra! ht
    have hp : 0 < Nat.find hex := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, zero_mul] at hlt
      exact hlt.not_ge ((R.mem a).mp a.property)
    apply Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    refine ⟨b,hb,hb0,?_⟩
    rw [Nat.cast_sub hp, Nat.cast_one]
    nlinarith [R.gap h hb0 ha0 ht]
  obtain ⟨c,hc,_⟩ := R.divides h ha0 hb0 hle
  exact ⟨c,hc⟩

lemma local_ring (R : DiscreteRing X v) (h : Weight X v) : IsLocalRing R.V where
  isUnit_or_isUnit_of_add_one := by
    intro a b hab
    rw [R.units_iff h,R.units_iff h]
    by_contra! hp
    have he := congrArg R.res hab
    rw [map_add,hp.1,hp.2,zero_add,map_one] at he
    exact zero_ne_one he

lemma maximal (R : DiscreteRing X v) (h : Weight X v) [IsLocalRing R.V] :
    Ideal.span {R.t} = IsLocalRing.maximalIdeal R.V := by
  ext x
  rw [Ideal.mem_span_singleton,← R.principal]
  change R.res x = 0 ↔ ¬IsUnit x
  rw [R.units_iff h,not_not]

lemma dvr (R : DiscreteRing X v) (h : Weight X v) : IsDiscreteValuationRing R.V := by
  have := R.local_ring h
  have := R.principal_ring h
  exact { not_a_field' := by
            rw [← R.maximal h, Ne, Ideal.span_singleton_eq_bot]
            exact R.t_ne_zero h }

private lemma denominator (R : DiscreteRing X v) (h : Weight X v) (hp : p.Prime) (x : X.F) :
    ∃ y : R.V, y ≠ 0 ∧ y.val ^ p * x ∈ R.V := by
  by_cases hx : x ∈ R.V
  · exact ⟨1,one_ne_zero,by simpa⟩
  have hx0 : x ≠ 0 := fun he => hx (he ▸ R.V.zero_mem)
  have he := h.2.2.1 _ _ (inv_ne_zero hx0) hx0
  rw [inv_mul_cancel₀ hx0,h.one] at he
  have hneg : v x < 0 := lt_of_not_ge (mt (R.mem x).mpr hx)
  have hi := (R.mem x⁻¹).mpr (by linarith)
  refine ⟨⟨x⁻¹,hi⟩,fun hz => inv_ne_zero hx0 (congrArg Subtype.val hz),?_⟩
  change (x⁻¹)^p*x ∈ R.V
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [hq,pow_succ,mul_assoc,inv_mul_cancel₀ hx0,mul_one]
  exact R.V.pow_mem hi _

private lemma full_rank {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] {N : ℕ}
    (M : Submodule A (Fin N → A))
    (h : ∀ i, ∃ x : M, x.val i ≠ 0 ∧ ∀ j, i ≠ j → x.val j = 0) :
    Module.finrank A M = N := by
  choose w hw hw' using h
  have hi : LinearIndependent A w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have he := congrArg M.subtype hc
    rw [map_sum,map_zero] at he
    have H := congrFun he i
    rw [Finset.sum_apply, Finset.sum_eq_single i] at H
    · exact (mul_eq_zero.mp H).resolve_right (hw i)
    · intro j _ hj
      rw [map_smul,Pi.smul_apply,Submodule.subtype_apply,hw' j i hj,smul_zero]
    · simp
  have hu := M.finrank_le
  rw [Module.finrank_fin_fun] at hu
  exact le_antisymm hu (by simpa using hi.fintype_card_le_finrank)

private lemma free_frobenius [CharP k p] (hp : p.Prime)
    (R : DiscreteRing X v) (h : Weight X v) (b : Projections X p n)
    (m : ℕ) (hm : ∀ x : R.V, ∀ i, (R.t.val)^m * b.coord i x ∈ R.V) :
    ∃ E : R.V ≃+ (Fin (p^n) → R.V), ∀ x y, E (x ^ p * y) = x • E y := by
  have := R.dvr h
  have ht : R.t.val ≠ 0 := fun he => R.t_ne_zero h (Subtype.ext he)
  let F : R.V →+ (Fin (p^n) → R.V) :=
    { toFun := fun x i => ⟨_,hm x i⟩
      map_zero' := by
        ext i
        change R.t.val ^ m * b.coord i 0 = 0
        have hz := b.coord_mul_pow i 0 1
        simp only [zero_pow hp.ne_zero,zero_mul,mul_one] at hz
        rw [hz,mul_zero]
      map_add' := by
        intro x y
        ext i
        change R.t.val ^ m * b.coord i (x.val+y.val) = _ + _
        rw [b.coord_add hp, mul_add] }
  have hinj : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    calc
      _ = _ := b.expansion x
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro i _
        have e := congrArg Subtype.val (congrFun he i)
        have ec : b.coord i x = b.coord i y := mul_left_cancel₀ (pow_ne_zero m ht) e
        rw [ec]
      _ = _ := (b.expansion y).symm
  have he (x y : R.V) : F (x ^ p * y) = x • F y := by
    ext i
    change R.t.val ^ m * b.coord i (x.val ^ p * y.val) =
      x.val * (R.t.val ^ m * b.coord i y)
    rw [b.coord_mul_pow, mul_left_comm]
  let M : Submodule R.V (Fin (p^n) → R.V) :=
    { carrier := Set.range F
      zero_mem' := ⟨0,map_zero F⟩
      add_mem' := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        exact ⟨x+y,map_add F _ _⟩
      smul_mem' := by
        rintro x _ ⟨y,rfl⟩
        exact ⟨_,he x y⟩ }
  have hr : Module.finrank R.V M = p^n := by
    apply full_rank
    intro i
    obtain ⟨y,hy,hy'⟩ := R.denominator h hp (b.basis i)
    let x : R.V := ⟨_,hy'⟩
    have hz (j : Fin (p^n)) : b.coord j x = if i = j then y.val else 0 := by
      apply b.unique _ (fun j => if i = j then y.val else 0)
      rw [Finset.sum_eq_single i]
      · simp [x,mul_comm]
      · intro l _ hl
        rw [ite_eq_right (Ne.symm hl),zero_pow hp.ne_zero,mul_zero]
      · simp
    refine ⟨⟨F x,⟨x,rfl⟩⟩,?_,?_⟩
    · intro h0
      have h0' : R.t.val ^ m * b.coord i x = 0 := congrArg Subtype.val h0
      rw [hz,ite_eq_left rfl] at h0'
      exact hy (Subtype.ext ((mul_eq_zero.mp h0').resolve_left (pow_ne_zero _ ht)))
    · intro j hj
      apply Subtype.ext
      change R.t.val ^ m * b.coord j x = 0
      rw [hz,ite_eq_right hj,mul_zero]
  let G : R.V →+ M := F.codRestrict M.toAddSubmonoid (fun x => ⟨x,rfl⟩)
  let e₁ := AddEquiv.ofBijective G
    ⟨fun _ _ eq => hinj (congrArg Subtype.val eq),fun u =>
      let ⟨x,hx⟩ := u.property
      ⟨x,Subtype.ext hx⟩⟩
  let e₂ := (Module.finBasisOfFinrankEq R.V M hr).equivFun
  refine ⟨e₁.trans e₂.toAddEquiv,fun x y => ?_⟩
  have hg : e₁ (x ^ p * y) = x • e₁ y := Subtype.ext (he x y)
  exact (congrArg e₂ hg).trans (map_smul e₂ _ _)

theorem power_basis [CharP k p] (hp : p.Prime)
    (R : DiscreteRing X v) (h : Weight X v) (hn : 0 < n) (b : Projections X p n)
    (m : ℕ) (hm : ∀ x : R.V, ∀ i, (R.t.val)^m * b.coord i x ∈ R.V) :
    PowerBasisSize (K := R.κ) p (p^(n-1)) := by
  have := R.dvr h
  let := X.scalars
  let kV : k →+* R.V := (algebraMap k X.F).codRestrict R.V
    (fun x => (R.mem _).mpr (h.2.1 x).symm.le)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP R.κ p := CharP.of_ringHom_of_ne_zero (R.res.comp kV) p hp.ne_zero
  obtain ⟨E,hE⟩ := R.free_frobenius hp h b m hm
  have he := residue_rank_formula R.res R.surj R.t R.principal (R.t_ne_zero h)
    (R.maximal h) E hE
  let L := (frobenius R.κ p).fieldRange
  have hd : Module.finrank L R.κ = p^(n-1) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← he, ← pow_succ',Nat.sub_add_cancel hn]
  have := Module.finite_of_finrank_pos (hd.symm ▸ pow_pos hp.pos _ : 0 < Module.finrank L R.κ)
  let b' := Module.finBasisOfFinrankEq L R.κ hd
  let e : R.κ ≃+* L := (frobenius R.κ p).rangeRestrictFieldEquiv
  have hx (z : Fin (p^(n-1)) → R.κ) :
      b'.equivFun.symm (fun i => e (z i)) = ∑ i, b' i * z i ^ p := by
    rw [b'.equivFun_symm_apply]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  refine ⟨b',fun f => ⟨fun i => e.symm (b'.equivFun f i),?_,?_⟩⟩
  · dsimp only
    rw [← hx (fun i => e.symm (b'.equivFun f i))]
    simp
  · intro z hz
    rw [← hx] at hz
    funext i
    rw [hz, LinearEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]

end BCHM.Graphs.DiscreteRing
end
end
