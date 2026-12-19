module

public import BCHM.Types.Bounded
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Clearing finitely many poles by sections of large ample multiples. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Bounded
variable {k : Type u} [Field k] {X U : Variety k}

private def CoversPrimes (H : Divisor X) (S : Finset (Prime X)) : Prop :=
  ∃ (m : ℕ) (t : X.F), 0 < m ∧ t ≠ 0 ∧
    (∀ Q, 0 ≤ (ord Q t : ℝ) + m*H Q) ∧
    ∀ Q ∈ S, 0 < (ord Q t : ℝ) + m*H Q

theorem generatesAtPrime {P : Prime X} {m : ℕ} {H : Divisor X} {s : X.F}
    (hs : s ≠ 0) (he : (ord P s : ℝ) + m*H P = 0) : GeneratesAt H m s P.val := by
  obtain ⟨D,hD,_⟩ := principalExists s hs
  let Z := support (D + m • H)
  have hZ : IsClosed Z := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨hs, ⟨Zᶜ,hZ.isOpen_compl⟩, ?_, fun Q hQ => ?_⟩
  · change P.val ∉ Z
    intro h
    obtain ⟨Q,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hQ,hPQ⟩ := Set.mem_iUnion.mp h
    have hle : P.val ≤ Q.val := specializes_iff_mem_closure.mpr hPQ
    have heq : P = Q := by
      apply Subtype.ext
      by_contra hn
      have hlt : P.val < Q.val :=
        lt_iff_le_not_ge.mpr ⟨hle, fun h => hn (Specializes.antisymm h hle).eq⟩
      have hc := Order.coheight_add_one_le hlt
      rw [P.property,Q.property] at hc
      norm_num at hc
    subst Q
    exact (Finsupp.mem_support_iff.mp hQ)
      (by simpa only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hD.2] using he)
  · by_contra h
    have hm : Q ∈ (D + m • H).support := Finsupp.mem_support_iff.mpr
      (by simpa only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hD.2] using h)
    exact (show Q.val ∉ Z from hQ)
      (Set.mem_iUnion.mpr ⟨Q,Set.mem_iUnion.mpr ⟨hm,subset_closure (Set.mem_singleton Q.val)⟩⟩)

theorem affineFactor (hx : IsNormal X.S) (V : X.S.Opens) (hV : IsAffineOpen V)
    (P : Prime X) (hP : P.val ∈ V) :
    ∃ a : X.F, a ≠ 0 ∧ 0 < ord P a ∧ ∀ Q : Prime X, Q.val ∈ V → 0 ≤ ord Q a := by
  have : Nonempty V := ⟨⟨P.val,hP⟩⟩
  have := primeStalkDVR hx P
  have := functionField_isFractionRing_of_isAffineOpen X.S V hV
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let f := algebraMap (X.S.presheaf.stalk P.val) X.S.functionField u
  have hf : f ≠ 0 := Scheme.algebraMap_functionField_ne_zero hu.ne_zero
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective Γ(X.S,V) f
  have hf' := div_ne_zero_iff.mp (hab ▸ hf : algebraMap Γ(X.S,V) X.S.functionField a /
    algebraMap Γ(X.S,V) X.S.functionField b ≠ 0)
  have ha : a ≠ 0 := fun h => hf'.1 (by simp [h])
  refine ⟨_,hf'.1,?_,fun Q hQ => Scheme.ord_algebraMap_section_nonneg ⟨Q.val,hQ⟩ ha⟩
  have ho : Scheme.ord f P.val = 1 := Scheme.ord_algebraMap_irreducible hu
  rw [← hab, Scheme.ord_div _ hf'.1 hf'.2] at ho
  have hb' := Scheme.ord_algebraMap_section_nonneg (⟨P.val,hP⟩ : V)
    (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  change 0 ≤ Scheme.ord (algebraMap Γ(X.S,V) X.S.functionField b) P.val at hb'
  unfold ord
  omega

private def AffineSection (H : Divisor X) : Prop :=
    ∃ (m : ℕ) (s : X.F) (V : X.S.Opens), 0 < m ∧ s ≠ 0 ∧ IsAffineOpen V ∧
      (∀ Q, 0 ≤ (ord Q s : ℝ) + m*H Q) ∧
      ∀ Q : Prime X, Q.val ∉ V → 0 < (ord Q s : ℝ) + m*H Q

private theorem nonzeroSection {π : X.S ⟶ U.S} [IsIso U.toSpec] {H : Divisor X}
    (hh : AmpleCartier π H) :
    AffineSection H := by
  have := IsAffine.of_isIso U.toSpec
  obtain ⟨m,s,V,hm,hs,hη,hV,hg⟩ := hh.2 ⟨⊤,isAffineOpen_top _⟩ (genericPoint X.S) trivial
  have hs0 := ((hg _).mp hη).2.1
  have hn (Q : Prime X) := (unroundedSectionTest _ _ _ _ hs0).mp hs Q trivial
  refine ⟨m,s,V,hm,hs0,hV,hn,fun Q hQ => (hn Q).lt_of_ne fun h => ?_⟩
  exact hQ ((hg _).mpr ⟨trivial,generatesAtPrime hs0 h.symm⟩)

private theorem coverOne {H : Divisor X}
    (hx : IsNormal X.S) (hh : AffineSection H) (P : Prime X) :
    CoversPrimes H {P} := by
  obtain ⟨m,s,V,hm,hs,hV,h₁,h₂⟩ := hh
  by_cases hP : P.val ∈ V
  · obtain ⟨a,ha,hpa,hQa⟩ := affineFactor hx V hV P hP
    have ht (Q : Prime X) : ∀ᶠ n : ℕ in atTop,
        0 ≤ (ord Q a : ℝ) + n*((ord Q s : ℝ) + m*H Q) := by
      by_cases h : Q.val ∈ V
      · exact Eventually.of_forall fun n => add_nonneg (by exact_mod_cast hQa Q h)
          (mul_nonneg (Nat.cast_nonneg n) (h₁ Q))
      have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_mul_const (h₂ Q h)
      exact (ht.eventually (eventually_ge_atTop (-(ord Q a : ℝ)))).mono fun n hn =>
        neg_le_iff_add_nonneg'.mp hn
    have he : ∀ᶠ n : ℕ in atTop, ∀ Q, 0 ≤ (ord Q a : ℝ) + n*((ord Q s : ℝ) + m*H Q) := by
      filter_upwards [(finiteOrderSupport a).eventually_all.mpr fun Q _ => ht Q] with n hn
      intro Q
      by_cases h : ord Q a = 0
      · simpa [h] using mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (h₁ Q)
      exact hn Q h
    obtain ⟨n,hn,hn'⟩ := (he.and (eventually_gt_atTop 0)).exists
    have eqn (Q : Prime X) : (ord Q (a*s^n) : ℝ) + (↑(n*m) : ℝ) * H Q =
        (ord Q a : ℝ) + n*((ord Q s : ℝ) + m*H Q) := by
      unfold ord
      rw [Scheme.ord_mul ha (pow_ne_zero _ hs), Scheme.ord_pow]
      push_cast
      ring
    refine ⟨n*m,a*s^n,Nat.mul_pos hn' hm,mul_ne_zero ha (pow_ne_zero _ hs),
      fun Q => (eqn Q).symm ▸ hn Q,fun Q hQ => ?_⟩
    obtain rfl := Finset.mem_singleton.mp hQ
    rw [eqn]
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr hpa) (mul_nonneg (Nat.cast_nonneg _) (h₁ _))
  · exact ⟨m,s,hm,hs,h₁, by simpa using h₂ P hP⟩

private theorem coverFinite {H : Divisor X}
    (hx : IsNormal X.S) (hh : AffineSection H) (S : Finset (Prime X)) :
    CoversPrimes H S := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨m,s,V,hm,hs,_,h₁,_⟩ := hh
    exact ⟨m,s,hm,hs,h₁,by simp⟩
  | @insert P S _ ih =>
    obtain ⟨m,s,hm,hs,h₁,h₂⟩ := coverOne hx hh P
    obtain ⟨n,t,hn,ht,h₃,h₄⟩ := ih
    have eqn (Q : Prime X) : (ord Q (s*t) : ℝ) + (↑(m+n) : ℝ)*H Q =
        ((ord Q s : ℝ) + m*H Q) + ((ord Q t : ℝ) + n*H Q) := by
      unfold ord
      rw [Scheme.ord_mul hs ht]
      push_cast
      ring
    refine ⟨m+n,s*t,Nat.add_pos_left hm n,mul_ne_zero hs ht,fun Q => ?_,fun Q hQ => ?_⟩
    · rw [eqn]; exact add_nonneg (h₁ Q) (h₃ Q)
    · rw [eqn]
      rcases Finset.mem_insert.mp hQ with rfl|hQ
      · exact add_pos_of_pos_of_nonneg (h₂ _ (Finset.mem_singleton_self _)) (h₃ _)
      · exact add_pos_of_nonneg_of_pos (h₁ _) (h₄ Q hQ)

private def Dominates (H : Divisor X) : Prop :=
  ∀ B : Divisor X, ∀ᶠ n : ℕ in atTop, ∃ t : X.F, t ≠ 0 ∧
    ∀ Q, B Q ≤ (ord Q t : ℝ) + n*H Q

private theorem dominates_smul {H : Divisor X}
    (hx : IsNormal X.S) (hh : AffineSection H) {c : ℝ} (hc : 0 < c) :
    Dominates (c • H) := by
  intro B
  let S := B.support ∪ H.support
  obtain ⟨m,t,hm,ht,h₁,h₂⟩ := coverFinite hx hh S
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let b (n : ℕ) := ⌊(n : ℝ)*c/m⌋₊
  have hb : Tendsto (fun n => (b n : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_nat_floor_atTop.comp
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hc).atTop_div_const hm'
  have hev (Q : Prime X) (hQ : Q ∈ S) : ∀ᶠ n : ℕ in atTop,
      B Q + m * |H Q| ≤ (b n : ℝ) * ((ord Q t : ℝ) + m*H Q) :=
    (hb.atTop_mul_const (h₂ Q hQ)).eventually (eventually_ge_atTop _)
  filter_upwards [S.finite_toSet.eventually_all.mpr hev] with n hn
  refine ⟨t^(b n),pow_ne_zero _ ht,fun Q => ?_⟩
  rw [Finsupp.smul_apply,smul_eq_mul,ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast]
  by_cases hQ : Q ∈ S
  · have h₃ : (b n : ℝ) * m ≤ n*c :=
      (le_div_iff₀ hm').mp (Nat.floor_le (by positivity))
    have h₄ : (n : ℝ)*c < ((b n : ℝ)+1)*m :=
      (div_lt_iff₀ hm').mp (Nat.lt_floor_add_one _)
    have h₅ : (↑m : ℝ) - (n*c - (b n : ℝ)*m) ≥ 0 := by linarith only [h₄]
    have h₆ := hn Q hQ
    unfold ord at h₆
    linarith only [h₆, mul_nonneg h₅ (abs_nonneg (H Q)),
      mul_nonneg (sub_nonneg.mpr h₃) (neg_le_iff_add_nonneg.mp (neg_le_abs (H Q)))]
  · have h₃ : B Q = 0 := by
      by_contra h
      exact hQ (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
    have h₄ : H Q = 0 := by
      by_contra h
      exact hQ (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h))
    simpa only [h₃,h₄,mul_zero,add_zero,ord] using
      (mul_nonneg (Nat.cast_nonneg (b n)) (h₁ Q))

private theorem Dominates.add {D G : Divisor X} (hd : Dominates D) (hg : Dominates G) :
    Dominates (D+G) := by
  intro B
  filter_upwards [hd B,hg 0] with n hn hn'
  obtain ⟨s,hs,h₁⟩ := hn
  obtain ⟨t,ht,h₂⟩ := hn'
  refine ⟨s*t,mul_ne_zero hs ht,fun Q => ?_⟩
  specialize h₁ Q
  specialize h₂ Q
  unfold ord at *
  rw [Scheme.ord_mul hs ht,Int.cast_add,Finsupp.add_apply]
  rw [Finsupp.zero_apply] at h₂
  linarith only [h₁,h₂]

theorem ampleDominates {H : Divisor X} (hx : IsNormal X.S) (hh : AbsoluteAmple H)
    (B : Divisor X) : ∀ᶠ n : ℕ in atTop, ∃ t : X.F, t ≠ 0 ∧
    ∀ Q, B Q ≤ (ord Q t : ℝ) + n*H Q := by
  obtain ⟨U,π,hU,_,r,c,A,h,rfl⟩ := hh
  suffices ∀ S : Finset (Fin (r+1)), S.Nonempty → Dominates (∑ i ∈ S, c i • A i) from
    this _ Finset.univ_nonempty B
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    intro _
    rw [Finset.sum_insert hi]
    have hd := dominates_smul hx (nonzeroSection (h i).2) (h i).1
    rcases S.eq_empty_or_nonempty with rfl|hS
    · simpa using hd
    exact hd.add (ih hS)

attribute [local instance] Variety.scalars

/-- The rational functions of an integral quasi-projective scheme are
generated as a field by finitely many germs from one affine chart. -/
theorem finiteRationalGenerators (X : Variety k) :
    ∃ s : Finset X.F, IntermediateField.adjoin k (s : Set X.F) = ⊤ := by
  obtain ⟨V,hV,hη,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X.S ∈ (⊤ : X.S.Opens) from trivial)
  have : Nonempty V := ⟨⟨_,hη⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X.S V hV
  have hft : LocallyOfFiniteType X.toSpec := by
    obtain ⟨n,i,_,_,hi⟩ := X.quasiProjective
    have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
    rw [← hi]
    infer_instance
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ V (by simp)
  let g := a.hom.comp e.hom
  let : Algebra k Γ(X.S,V) := g.toAlgebra
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have hf : Algebra.FiniteType k Γ(X.S,V) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hV _).comp he
  let f := (X.S.germToFunctionField V).hom
  have hc (z : k) : f (algebraMap k Γ(X.S,V) z) = algebraMap k X.F z := by
    change X.S.germToFunctionField V (X.S.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
      (X.toSpec.appTop (e z))) = X.S.germToFunctionField ⊤ (X.toSpec.appTop (e z))
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  obtain ⟨s,hs⟩ := hf.1
  let F := IntermediateField.adjoin k ((s.image f : Finset X.F) : Set X.F)
  have hmem (x : Γ(X.S,V)) : f x ∈ F := by
    have h : x ∈ Algebra.adjoin k (s : Set Γ(X.S,V)) := by rw [hs]; trivial
    induction h using Algebra.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin _ _ (Finset.mem_image_of_mem f hy)
    | algebraMap z => rw [hc]; exact F.algebraMap_mem z
    | add x y _ _ hx hy => rw [map_add]; exact F.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact F.mul_mem hx hy
  refine ⟨s.image f, top_unique (fun z _ => ?_)⟩
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective Γ(X.S,V) z
  exact F.div_mem (hmem x) (hmem y)

private theorem ratioOfDominates {H : Divisor X} (ha : Dominates H)
    (x : X.F) : ∀ᶠ n : ℕ in atTop, x ∈ ratios (complete H n) := by
  by_cases h : x = 0
  · filter_upwards [ha 0] with n hn
    obtain ⟨t,ht,h₁⟩ := hn
    exact ⟨0,Or.inl rfl,t,(unroundedSectionTest _ _ _ _ ht).mpr (fun Q _ => h₁ Q),ht,
      by rw [h,zero_div]⟩
  obtain ⟨D,hD,_⟩ := principalExists x h
  filter_upwards [ha (0 ⊔ -D)] with n hn
  obtain ⟨t,ht,h₁⟩ := hn
  refine ⟨x*t,?_,t,?_,ht,by rw [mul_div_cancel_right₀ _ ht]⟩
  · apply (unroundedSectionTest _ _ _ _ (mul_ne_zero h ht)).mpr
    intro Q _
    have hb := ((show -D ≤ 0 ⊔ -D from le_sup_right) Q).trans (h₁ Q)
    rw [Finsupp.neg_apply,hD.2] at hb
    unfold ord at hb ⊢
    rw [Scheme.ord_mul h ht,Int.cast_add]
    linarith
  · exact (unroundedSectionTest _ _ _ _ ht).mpr fun Q _ =>
      ((show (0 : Divisor X) ≤ 0 ⊔ -D from le_sup_left) Q).trans (h₁ Q)

theorem eventuallyRatio {H : Divisor X} (hx : IsNormal X.S) (ha : AbsoluteAmple H)
    (x : X.F) : ∀ᶠ n : ℕ in atTop, x ∈ ratios (complete H n) :=
  ratioOfDominates (ampleDominates hx ha) x

theorem embeddingRatio {H : Divisor X} {d : ℕ} {s : Fin d → X.F}
    (hx : IsNormal X.S) (he : Embedding H s)
    (x : X.F) : ∀ᶠ n : ℕ in atTop, x ∈ ratios (complete H n) := by
  obtain ⟨i,_⟩ := he.2.2.1 (genericPoint X.S)
  obtain ⟨V,_,hV,hg,_⟩ := he.2.2.2 i
  obtain ⟨hs0,hs⟩ := he.2.1 i
  have hn (Q : Prime X) := (unroundedSectionTest H ⊤ 1 _ hs0).mp hs Q trivial
  have hc : AffineSection H := ⟨1,s i,V,one_pos,hs0,hV,hn,fun Q hQ =>
    (hn Q).lt_of_ne fun h => hQ ((hg _).mpr (generatesAtPrime hs0 h.symm))⟩
  have hd := dominates_smul hx hc (c := 1) one_pos
  rw [one_smul] at hd
  exact ratioOfDominates hd x

end BCHM.Bounded
end
end
