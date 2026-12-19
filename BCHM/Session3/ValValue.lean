module

public import BCHM.Session3.ValCenter
import BCHM.Session3.ValWeighted
import Mathlib.Topology.LocallyFinite

/-! Continuous evaluation of a real Cartier divisor on the space of centred weights. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X : Variety k} {v : X.F → ℝ}

lemma Weight.zpow (h : Weight X v) (x : X.F) (hx : x ≠ 0) (n : ℤ) :
    v (x^n) = (n : ℝ) * v x := by
  cases n with
  | ofNat n => simpa using h.pow x hx n
  | negSucc n => simp [zpow_negSucc,h.inverse,h.pow _ hx]; ring

lemma Weight.prod {ι : Type*} (h : Weight X v) (s : Finset ι) (f : ι → X.F)
    (hf : ∀ i ∈ s, f i ≠ 0) : v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [h.one]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      h.2.2.1 _ _ hf.1 (Finset.prod_ne_zero_iff.mpr hf.2), ih hf.2]

lemma Value.zero (h : Weight X v) (hn : IsNormal X.S) {d : ℝ}
    (hd : Value v (0 : Divisor X) d) : d = 0 := by
  obtain ⟨x,V,r,c,f,hc,hx,hf,hord,rfl⟩ := hd
  by_contra hne
  obtain ⟨φ,n,hneq,he⟩ := integerFunctionalWeighted c (fun i => v (f i)) hne
  let t := ∏ i, f i ^ n i
  have ht (P : Prime X) (hP : P.val ∈ V) : ord P t = 0 := by
    have hh := congrArg φ (hord P hP).symm
    rw [Finsupp.zero_apply,map_zero] at hh
    have hh' : φ (∑ i, c i * (ord P (f i) : ℝ)) = (ord P t : ℚ) := by
      unfold ord t
      rw [map_sum,Scheme.ord_prod _ _ _ (fun i _ => zpow_ne_zero _ (hf i)), Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Scheme.ord_zpow, mul_comm (c i), ← zsmul_eq_mul, map_zsmul, he, zsmul_eq_mul,
        Int.cast_mul, mul_comm]
    exact_mod_cast hh'.symm.trans hh
  have hr (z : X.F) (hz : ∀ P : Prime X, P.val ∈ V → 0 ≤ ord P z) : 0 ≤ v z := by
    obtain ⟨s,hs⟩ := pullRegularGerm (.identity X) hn V x hx z hz
    change germ X x s = z at hs
    rw [← hs]
    exact hc.nonneg h _
  have hge := hr t (fun P hP => (ht P hP).ge)
  have hle := hr t⁻¹ (fun P hP => by
    have he := ht P hP
    unfold ord at *
    rw [Scheme.ord_inv,he,neg_zero])
  rw [h.inverse] at hle
  apply hneq
  have hzero : v t = 0 := le_antisymm (neg_nonneg.mp hle) hge
  unfold t at hzero
  rw [h.prod _ _ (fun i _ => zpow_ne_zero _ (hf i))] at hzero
  simpa only [h.zpow _ (hf _)] using hzero

lemma Value.sub (h : Weight X v) {D E : Divisor X} {a b : ℝ}
    (ha : Value v D a) (hb : Value v E b) : Value v (D-E) (a-b) := by
  obtain ⟨x,V,m,c,f,hx,hV,hf,hd,ha⟩ := ha
  obtain ⟨y,U,n,d,g,hy,hU,hg,he,hb⟩ := hb
  rw [← h.center_unique hx hy] at hU
  refine ⟨x,V ⊓ U,m+n,Fin.append c (fun i => -d i),Fin.append f g,
    hx,⟨hV,hU⟩,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [hf,hg]
  · intro P hP
    rw [Finsupp.sub_apply,hd P hP.1,he P hP.2, Fin.sum_univ_add]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]
  · rw [ha,hb,Fin.sum_univ_add]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]

lemma Value.unique (h : Weight X v) (hn : IsNormal X.S) {D : Divisor X} {a b : ℝ}
    (ha : Value v D a) (hb : Value v D b) : a = b :=
  sub_eq_zero.mp (Value.zero h hn (by simpa using ha.sub h hb))

lemma RCartier.value_exists (D : Divisor X) (hd : RCartier D)
    (hv : Centered X v) : ∃ d, Value v D d := by
  obtain ⟨x,hx⟩ := hv.2
  obtain ⟨U,r,c,f,hU,hf,hD⟩ := hd.localData x
  exact ⟨_,x,U,r,c,f,hx,hU,hf,hD,rfl⟩

lemma RCartier.continuous_value (hn : IsNormal X.S) (D : Divisor X) (hc : RCartier D) :
    ∃ e : (X.F → ℝ) → ℝ, ContinuousOn e {v | Centered X v} ∧
      ∀ v, Centered X v → Value v D (e v) := by
  let T : Set (X.F → ℝ) := {v | Centered X v}
  choose e he using fun v : T => RCartier.value_exists D hc v.property
  let E := fun v => if h : v ∈ T then e ⟨v,h⟩ else 0
  have hv (v) (h : Centered X v) : Value v D (E v) := by
    unfold E
    rw [dite_eq_left (show v ∈ T from h)]
    exact he ⟨v,h⟩
  refine ⟨E,?_,hv⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hchart (x : X.S) : ∃ (U : X.S.Opens) (g : (X.F → ℝ) → ℝ),
      x ∈ U ∧ IsAffineOpen U ∧ Continuous g ∧
      ∀ v : T, ∀ y ∈ U, Center X v.val y → g v = E v := by
    obtain ⟨V,r,c,f,hV,hf,hD⟩ := hc.localData x
    obtain ⟨_,⟨U,hU,rfl⟩,hx,hUV⟩ := X.S.isBasis_affineOpens.exists_subset_of_mem_open
      hV V.isOpen
    refine ⟨U,fun v => ∑ i, c i * v (f i),hx,hU,?_,?_⟩
    · exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply _))
    intro v y hy hcy
    exact Value.unique v.property.1 hn ⟨y,V,r,c,f,hcy,hUV hy,hf,hD,rfl⟩ (hv _ v.property)
  choose U g hu ha hg he' using hchart
  have := X.compact
  obtain ⟨t,ht⟩ := finite_cover_nhds (U := fun x => (U x : Set X.S))
    (fun x => (U x).isOpen.mem_nhds (hu x))
  let S (i : t) := {v : T | ∃ y ∈ U i.val, Center X v.val y}
  have hcov : ⋃ i, S i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨y,hy⟩ := v.property.2
    obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp (show y ∈ ⋃ z ∈ t, (U z : Set X.S) by
      rw [ht]; exact trivial)
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,y,hxy,hy⟩
  apply (locallyFinite_of_finite S).continuous hcov
  · intro i
    let A := U i.val
    have : Nonempty A := ⟨⟨i.val,hu _⟩⟩
    have heq : S i = ⋂ s : Γ(X.S,A),
        {v : T | 0 ≤ v.val (algebraMap Γ(X.S,A) X.S.functionField s)} := by
      ext v
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · rintro ⟨y,hy,hc⟩
        exact (hc.affine_iff v.property.1 A (ha _)).mp hy
      · intro h
        obtain ⟨y,hy⟩ := v.property.2
        exact ⟨y,(hy.affine_iff v.property.1 A (ha _)).mpr h,hy⟩
    rw [heq]
    exact isClosed_iInter fun s => isClosed_le continuous_const
      ((continuous_apply _).comp continuous_subtypeVal)
  · intro i
    apply ((hg i.val).comp (continuous_subtypeVal (p := fun w => w ∈ T))).continuousOn.congr
    rintro v ⟨y,hy,hcy⟩
    exact (he' i.val v y hy hcy).symm

end BCHM.Graphs
end
end
