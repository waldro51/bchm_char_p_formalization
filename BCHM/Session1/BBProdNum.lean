module

public import BCHM.Session1.BBBaseGrowth
public import BCHM.Session1.BBPair
public import BCHM.Session1.BBProduct
public import BCHM.Session1.BBSystem
public import BCHM.Session1.MultiSystem
public import Mathlib.Analysis.SpecificLimits.Basic
public import BCHM.Session1.BBPointModel
import BCHM.Session1.Pencil
import BCHM.Session1.AmpleTwist
import BCHM.Session1.ProjectiveAmple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! On a curve the first difference of a sufficiently ample twist is
the degree. This argument uses only generation at a point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.BB.Products
open Line Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {T : Variety k}

/-- Removing a point imposes one condition when a section generates
there, and none otherwise. -/
theorem remove_point (hn : IsNormal T.S) (hp : IsHProjective T.toSpec)
    (hd : topologicalKrullDim T.S = 1) (D : Divisor T) (P : Prime T) :
    (hZero D = hZero (D-P.divisor) ∧
      ¬ ∃ z, IsSection D ⊤ 1 z ∧ GeneratesAt D 1 z P.val) ∨
      hZero D = hZero (D-P.divisor)+1 := by
  let U := sections (D-P.divisor) 1
  let V := sections D 1
  have hu : U ≤ V := by
    apply Submodule.span_le.mpr
    intro t ht
    by_cases h : t = 0
    · rw [h];exact zero_mem _
    refine (Top.mem hn h).mpr fun Q => ?_
    have he := (Top.order h).mp ht Q
    rw [Finsupp.sub_apply,Prime.divisor,Finsupp.single_apply] at he
    split at he <;> linarith
  have reduce {t : T.F} (ht : t ∈ V)
      (he : t ≠ 0 → 1 ≤ (ord P t : ℝ) + D P) : t ∈ U := by
    by_cases h : t = 0
    · rw [h]; exact zero_mem _
    refine (Top.mem hn h).mpr fun Q => ?_
    rw [Finsupp.sub_apply,Prime.divisor]
    by_cases e : Q = P
    · subst Q
      rw [Finsupp.single_eq_same]
      linarith [he h]
    rw [Finsupp.single_eq_of_ne e,sub_zero]
    exact (Top.mem hn h).mp ht Q
  have notMem {t : T.F} (ht : GeneratesAt D 1 t P.val) : t ∉ U := by
    intro hm
    obtain ⟨ht,W,hW,he⟩ := ht
    have hg := he P hW
    have hr := (Top.mem hn ht).mp hm P
    rw [Nat.cast_one,one_mul] at hg
    rw [Finsupp.sub_apply,Prime.divisor,Finsupp.single_eq_same] at hr
    linarith
  by_cases eq : V ≤ U
  · exact .inl ⟨congrArg (fun W : Submodule k T.F => Module.finrank k W)
      (le_antisymm eq hu),fun ⟨t,ht,hg⟩ => notMem hg (eq (Submodule.subset_span ht))⟩
  right
  obtain ⟨z,hz,hne⟩ := Set.not_subset.mp (show ¬ (V : Set T.F) ⊆ U from eq)
  have hz0 : z ≠ 0 := fun h => hne (h.symm ▸ U.zero_mem)
  have hzp : (ord P z : ℝ) + D P < 1 :=
    lt_of_not_ge fun e => hne (reduce hz fun _ => e)
  have hz' := (Top.mem hn hz0).mp hz P
  have := T.locallyFiniteType
  have := primeStalkDVR hn P
  obtain ⟨α,β,hα,hβ,hker⟩ := evaluationAtClosed (X := T) _
    (Dimension.CurveTheory.closedPrime hd P)
  have he : V = U ⊔ Submodule.span k {z} := by
    refine le_antisymm ?_ (sup_le hu ((Submodule.span_singleton_le_iff_mem z V).mpr hz))
    intro t ht
    by_cases h : t = 0
    · rw [h]; exact zero_mem _
    have ho : 0 ≤ ord P (t/z) := by
      rw [ord,Scheme.ord_div _ h hz0]
      have hle : (ord P z : ℝ) < ord P t + 1 := by linarith [(Top.mem hn h).mp ht P]
      have hle' : ord P z < ord P t + 1 := by exact_mod_cast hle
      unfold ord at *
      omega
    obtain ⟨a,ha⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) _).mpr ho
    let c := β a
    have hg : a - α c ∈ IsLocalRing.maximalIdeal _ := by
      rw [← hker,map_sub,hβ,sub_self]
    have hx : t - c • z ∈ U := by
      apply reduce (V.sub_mem ht (V.smul_mem c hz))
      intro hw
      have hf : (algebraMap _ T.S.functionField (a-α c)) * z = t - c • z := by
        rw [map_sub,ha,hα,sub_mul,div_mul_cancel₀ _ hz0,Algebra.smul_def]
      have he : algebraMap _ T.S.functionField (a-α c) ≠ 0 :=
        left_ne_zero_of_mul (show algebraMap _ T.S.functionField (a-α c) * z ≠ 0 by rwa [hf])
      have he' : a-α c ≠ 0 := fun h => he (by rw [h,map_zero])
      have hy := (Scheme.mem_maximalIdeal_iff_one_le_ord he').mp hg
      rw [← hf,ord,Scheme.ord_mul he hz0,Int.cast_add]
      have hy' : (1:ℝ) ≤ Scheme.ord (algebraMap _ T.S.functionField (a-α c)) P.val :=
        by exact_mod_cast hy
      unfold ord at hz'
      linarith
    exact Submodule.mem_sup.mpr ⟨_,hx,c • z,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,
      sub_add_cancel _ _⟩
  have : Module.Finite k U := Module.Finite.of_fg (sections_finite hn
    (pointIso k) (pointProjective hp) _ _)
  have hr := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span k {z})
  rw [← he,(Submodule.disjoint_span_singleton_of_notMem hne).eq_bot,finrank_bot,add_zero,
    finrank_span_singleton hz0] at hr
  exact hr

theorem curve_twist (hn : IsNormal T.S) (hp : IsHProjective T.toSpec)
    (hd : topologicalKrullDim T.S = 1) {A : Divisor T} (ha : AbsAmple A)
    (hc : Cartier A) (D : Divisor T) (hD : Cartier D) :
    ∀ᶠ n : ℕ in atTop, (hZero (n • A+D) : ℝ) = hZero (n • A) + total T D := by
  let Good (G : Divisor T) := Cartier G ∧
    ∀ᶠ n : ℕ in atTop, (hZero (n • A+G) : ℝ) = hZero (n • A) + total T G
  have base : Good 0 := ⟨Comparison.cartierZero,by simp⟩
  have prime := Dimension.CurveTheory.primeCartier hd hn
  have step (G : Divisor T) (hg : Cartier G) (P : Prime T) : Good G ↔ Good (G-P.divisor) := by
    have he : ∀ᶠ n : ℕ in atTop, (hZero (n • A+G) : ℝ) =
        hZero (n • A+(G-P.divisor)) + 1 := by
      filter_upwards [eventualFree hn ha hc (cartier_neg hg)] with n hn'
      rw [sub_neg_eq_add] at hn'
      obtain ⟨z,hz,he⟩ := hn' P.val
      have h := (remove_point hn hp hd (n • A+G) P).resolve_left
        (fun hh => hh.2 ⟨z,hz,he⟩)
      rw [add_sub_assoc] at h
      exact_mod_cast h
    have ht : total T P.divisor = 1 := Dimension.CurveTheory.primeTotal P
    constructor
    · rintro ⟨_,h⟩
      refine ⟨Dimension.CurveTheory.subCartier hg (prime P),?_⟩
      filter_upwards [he,h] with n hn h
      rw [map_sub,ht]
      linarith
    rintro ⟨_,h⟩
    refine ⟨hg,?_⟩
    filter_upwards [he,h] with n hn h
    rw [map_sub,ht] at h
    linarith
  have add (G : Divisor T) (hg : Good G) (P : Prime T) (m : ℤ) :
      Good (G + Finsupp.single P (m : ℝ)) := by
    induction m using Int.induction_on with
    | zero => simpa using hg
    | succ n ih =>
      have h := (step _ (cartier_add ih.1 (prime P)) P).mpr (by simpa using ih)
      rwa [Int.cast_add,Int.cast_one,Finsupp.single_add,← add_assoc]
    | pred n ih =>
      have h := (step _ ih.1 P).mp ih
      rwa [Int.cast_sub,Int.cast_one,Finsupp.single_sub,← add_sub_assoc]
  have sum (s : Finset (Prime T)) : Good (∑ P ∈ s, Finsupp.single P (D P)) := by
    induction s using Finset.induction_on with
    | empty => simpa using base
    | @insert P s h ih =>
      obtain ⟨n,hn⟩ := coeff_integer hD P
      rw [Finset.sum_insert h,add_comm,hn]
      exact add _ ih P n
  have h : Good D := (Finsupp.sum_single D) ▸ (sum D.support)
  exact h.2

theorem ample_curve_size (hn : IsNormal T.S) (hp : IsHProjective T.toSpec)
    (hd : topologicalKrullDim T.S = 1) {A : Divisor T} (ha : AbsAmple A) (hc : Cartier A) :
    Tendsto (fun n : ℕ => (hZero (n • A) : ℝ) / n) atTop (𝓝 (total T A)) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (curve_twist hn hp hd ha hc A hc)
  let c : ℝ := hZero (m • A) - m * total T A
  have eq (n : ℕ) (h : m ≤ n) : (hZero (n • A) : ℝ) = n * total T A + c := by
    induction n,h using Nat.le_induction with
    | base => unfold c;ring
    | succ n hn ih => rw [succ_nsmul,hm n hn,ih,Nat.cast_succ];ring
  have hl : Tendsto (fun n : ℕ => total T A + c / n) atTop (𝓝 (total T A)) := by
    simpa using (tendsto_const_nhds (x := total T A)).add
      (tendsto_const_nhds (x := c) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply hl.congr'
  filter_upwards [eventually_ge_atTop m,eventually_gt_atTop 0] with n hn hn'
  rw [eq n hn,add_div,mul_div_cancel_left₀ _ (by exact_mod_cast hn'.ne' : (n : ℝ) ≠ 0)]

theorem curve_effective_bound (hn : IsNormal T.S) (hp : IsHProjective T.toSpec)
    (hd : topologicalKrullDim T.S = 1) (D G : Divisor T) (hg : Cartier G) (he : 0 ≤ G) :
    (hZero (D+G) : ℝ) ≤ hZero D + total T G := by
  let Good (L : Divisor T) := (hZero (D+L) : ℝ) ≤ hZero D + total T L
  have step (L : Divisor T) (hl : Good L) (P : Prime T) : Good (L+P.divisor) := by
    have h := remove_point hn hp hd (D + L + P.divisor) P
    rw [add_sub_cancel_right] at h
    have le : (hZero (D+L+P.divisor) : ℝ) ≤ hZero (D+L) + 1 := by
      rcases h with ⟨h,_⟩ | h
      · rw [h]; linarith
      exact le_of_eq (by exact_mod_cast h)
    have ht : total T P.divisor = 1 := Dimension.CurveTheory.primeTotal P
    unfold Good at *
    rw [← add_assoc,map_add,ht]
    linarith
  have add (L : Divisor T) (hl : Good L) (P : Prime T) (m : ℕ) :
      Good (L + Finsupp.single P (m : ℝ)) := by
    induction m with
    | zero => simpa using hl
    | succ n ih =>
      have h := step _ ih P
      rwa [Nat.cast_succ,Finsupp.single_add,← add_assoc]
  have sum (s : Finset (Prime T)) : Good (∑ P ∈ s, Finsupp.single P (G P)) := by
    induction s using Finset.induction_on with
    | empty => simp [Good]
    | @insert P s h ih =>
      obtain ⟨n,hn⟩ := coeff_integer hg P
      have hge : 0 ≤ G P := he P
      rw [hn] at hge
      have hn' : 0 ≤ n := by exact_mod_cast hge
      rw [Finset.sum_insert h,add_comm,hn,← Int.toNat_of_nonneg hn']
      push_cast
      exact add _ ih P n.toNat
  have h : Good G := (Finsupp.sum_single G) ▸ (sum G.support)
  exact h

theorem curve_bound (hn : IsNormal T.S) (hp : IsHProjective T.toSpec)
    (hd : topologicalKrullDim T.S = 1) {D : Divisor T} (hD : Cartier D)
    (he : 0 ≤ total T D) : (hZero D : ℝ) ≤ 1 + total T D := by
  obtain ⟨P⟩ := hasPrime hd
  obtain ⟨d,hd'⟩ := total_integer hD
  let n := d.toNat+1
  let E := n • P.divisor
  have heq : total T E = 1 + total T D := by
    have ht : total T P.divisor = 1 := Dimension.CurveTheory.primeTotal P
    rw [hd'] at he
    have h : 0 ≤ d := by exact_mod_cast he
    unfold E n
    rw [map_nsmul,nsmul_eq_mul,ht,mul_one,Nat.cast_add,Nat.cast_one,hd',add_comm]
    exact congrArg (fun x : ℝ => 1+x) (by exact_mod_cast Int.toNat_of_nonneg h)
  have hz : hZero (D-E) = 0 := by
    by_contra h
    obtain ⟨z,hz,hs⟩ := Dimension.CurveTheory.nonzeroSection _ (Nat.pos_of_ne_zero h)
    obtain ⟨F,hF,_⟩ := principalExists _ hz
    have hzero : total T F = 0 := Dimension.CurveTheory.principalTotal hp hd hn hF
    have hge : 0 ≤ F+(D-E) := by
      intro Q
      rw [Finsupp.zero_apply,Finsupp.add_apply,hF.2]
      exact (Top.order hz).mp hs Q
    have hg : 0 ≤ total T (F+(D-E)) := Dimension.CurveTheory.totalNonneg hge
    rw [map_add,hzero,map_sub,heq] at hg
    linarith
  have ht : 0 ≤ P.divisor := fun Q => by
    rw [Finsupp.zero_apply,Prime.divisor,Finsupp.single_apply]
    split <;> norm_num
  have h := curve_effective_bound hn hp hd (D-E) E
    (Comparison.cartierNat (Dimension.CurveTheory.primeCartier hd hn P) n) (nsmul_nonneg ht _)
  rwa [sub_add_cancel,hz,Nat.cast_zero,zero_add,heq] at h

theorem curve_size (hn : IsNormal T.S) (hp : IsHProjective T.toSpec)
    (hd : topologicalKrullDim T.S = 1) (A : Divisor T) (ha : Cartier A)
    (he : 0 ≤ total T A) :
    Tendsto (fun n : ℕ => (hZero (n • A) : ℝ) / n) atTop (𝓝 (total T A)) := by
  obtain ⟨B,hB,hpos⟩ := effectiveAmple hn (pointProjective hp)
  obtain ⟨r,hr⟩ := (ample_twists hn (pointIso k)
    (show IntegralAmple (X := T) (U := base k) T.toSpec B from ⟨hB.1,ampleOfCartier hB⟩) ha).exists
  let L := r • B
  have hl : AbsAmple (A+L) := ⟨_,_,pointIso k,pointProjective hp,hr.2⟩
  have low := (ample_curve_size hn hp hd hl hr.1).sub (tendsto_const_nhds (x := total T L))
  rw [map_add,add_sub_cancel_right] at low
  have high : Tendsto (fun n : ℕ => total T A + 1 / n) atTop (𝓝 (total T A)) := by
    simpa using (tendsto_const_nhds (x := total T A)).add
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn'
    have hpos' : (0 : ℝ) < n := by exact_mod_cast hn'
    have h := curve_effective_bound hn hp hd (n • A) (n • L)
      (Comparison.cartierNat (Comparison.cartierNat hB.1 r) n) (nsmul_nonneg (nsmul_nonneg hpos r) n)
    rw [map_nsmul,nsmul_eq_mul,← smul_add n A L] at h
    rw [sub_le_iff_le_add,add_comm ((hZero (n • A) : ℝ) / n),
      add_div_eq_mul_add_div _ _ hpos'.ne',div_le_div_iff_of_pos_right hpos']
    linarith
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hpos' : (0 : ℝ) < n := by exact_mod_cast hn'
  have h := curve_bound hn hp hd (Comparison.cartierNat ha n)
    (by rw [map_nsmul,nsmul_eq_mul];exact mul_nonneg hpos'.le he)
  rw [map_nsmul,nsmul_eq_mul] at h
  rw [add_div_eq_mul_add_div _ _ hpos'.ne',div_le_div_iff_of_pos_right hpos']
  linarith
end BCHM.BB.Products
end


/-! Segre coordinates on the product of two embedded curves. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Products
open Session1 Line Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {T P S : Variety k} {m n : ℕ}
    {A : Divisor T} {B : Divisor P} {M L : Divisor S} {C : Product T P S}

section
variable {f : S.S ⟶ T.S} {e : T.F →ₐ[k] S.F}
theorem Pull.add {N : Divisor S} {D : Divisor T}
    (h : Pull f e A M) (h' : Pull f e D N) : Pull f e (A+D) (M+N) := by
  obtain ⟨H,hH⟩ := pull (i := e) h.comp h.normal (cartier_add h.source h'.source)
  have e : H = M+N := by
    ext Q
    obtain ⟨a,ha⟩ := frames_of_cartier h.source (f Q.val)
    obtain ⟨b,hb⟩ := frames_of_cartier h'.source (f Q.val)
    obtain ⟨U,hU,_,hu⟩ := hH.frame (addFrame ha hb)
    obtain ⟨V,hV,_,hv⟩ := addFrame (h.frame ha) (h'.frame hb)
    rw [hu Q hU,hv Q hV,map_mul]
  exact e ▸ hH

theorem Pull.mul (h : Pull f e A M) {n : ℕ} (hn : 0 < n) :
    Pull f e (n • A) (n • M) := by
  induction n,hn using Nat.le_induction with
  | base => simpa using h
  | succ n _ ih => rw [succ_nsmul,succ_nsmul];exact ih.add h

theorem Pull.section (h : Pull f e A M) {x : T.F}
    (hx : IsSection A ⊤ 1 x) : IsSection M ⊤ 1 (e x) := by
  by_cases ha : e x = 0
  · exact Or.inl ha
  apply (unroundedSectionTest _ _ _ _ ha).mpr
  intro Q _
  obtain ⟨t,ht⟩ := frames_of_cartier h.source (f Q.val)
  obtain ⟨U,hU,hn,hm⟩ := h.frame ht
  obtain ⟨u,hu⟩ := Pairing.section_germ h.normal ht hx
  have he := h.comp.germ Q.val u
  rw [hu] at he
  have hg : e t * e x = _ := (map_mul e t x).symm.trans he
  have hv : f.stalkMap Q.val u ≠ 0 :=
    fun hz => (mul_ne_zero hn ha) (by rw [hg,hz,map_zero])
  rw [Nat.cast_one,one_mul,hm Q hU,add_comm,← Int.cast_add,ord,ord,
    ← Scheme.ord_mul hn ha,hg]
  exact_mod_cast Scheme.ord_algebraMap_nonneg hv

end

theorem Pull.gen (h : Pull C.a C.i A M) {x : T.F} (hx : IsSection A ⊤ 1 x) (y : S.S) :
    GeneratesAt M 1 (C.i x) y ↔ GeneratesAt A 1 x (C.a y) := by
  obtain ⟨t,ht⟩ := frames_of_cartier h.source (C.a y)
  obtain ⟨u,hu⟩ := Pairing.section_germ C.nT ht hx
  have he := C.compatible.germ y u
  rw [hu] at he
  have hg : C.i t * C.i x = _ := (map_mul C.i t x).symm.trans he
  rw [unitIff C.normal (h.frame ht) _ hg.symm,unitIff C.nT ht _ hu]
  exact ⟨isUnit_of_map_unit (C.a.stalkMap y).hom _,fun h => h.map (C.a.stalkMap y).hom⟩

theorem genProduct (h : Pull C.a C.i A M) (h' : Pull C.b C.flip.i B L)
    {x : T.F} {z : P.F} (hx : x ≠ 0) (hz : z ≠ 0)
    (hx' : IsSection A ⊤ 1 x) (hz' : IsSection B ⊤ 1 z) (y : S.S) :
    GeneratesAt (M+L) 1 (C.i x * C.flip.i z) y ↔
      GeneratesAt A 1 x (C.a y) ∧ GeneratesAt B 1 z (C.b y) := by
  have hi : C.i x ≠ 0 := (map_ne_zero_iff _ C.i.injective).mpr hx
  have hj : C.flip.i z ≠ 0 := (map_ne_zero_iff _ C.flip.i.injective).mpr hz
  have hu := (unroundedSectionTest _ _ _ _ hi).mp (h.section hx')
  have hv := (unroundedSectionTest _ _ _ _ hj).mp (h'.section hz')
  rw [← h.gen hx']
  erw [← Pull.gen (C := C.flip) h' hz' y]
  have hw (Q : Prime S) : (ord Q (C.i x * C.flip.i z) : ℝ) + 1 * (M+L) Q =
      ((ord Q (C.i x) : ℝ) + 1*M Q) + ((ord Q (C.flip.i z) : ℝ) + 1*L Q) := by
    rw [ord,ord,ord,Scheme.ord_mul hi hj,Int.cast_add,Finsupp.add_apply];ring
  simp only [GeneratesAt,Nat.cast_one]
  constructor
  · rintro ⟨_,U,hU,h⟩
    have he (Q) (hq : Q.val ∈ U) := h Q hq
    refine ⟨⟨hi,U,hU,fun Q hq => ?_⟩,⟨hj,U,hU,fun Q hq => ?_⟩⟩ <;>
      have h₁ := hu Q trivial <;> have h₂ := hv Q trivial <;>
      rw [Nat.cast_one] at h₁ h₂ <;> linarith [hw Q,he Q hq]
  rintro ⟨⟨_,U,hU,h⟩,⟨_,V,hV,h'⟩⟩
  exact ⟨mul_ne_zero hi hj,U ⊓ V,⟨hU,hV⟩,
    fun Q hQ => by rw [hw,h Q hQ.1,h' Q hQ.2,add_zero]⟩
end BCHM.BB.Products
end

/-! Coordinate rings of the Segre charts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Products
open Session1 Line Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {T P S : Variety k} {m n : ℕ}
  {A : Divisor T} {B : Divisor P} {M L : Divisor S} {C : Product T P S}

theorem prodSec (C : Product T P S)
    {W : S.S.Opens} [Nonempty W] {U : T.S.Opens} [Nonempty U]
    (hu : W ≤ C.a ⁻¹ᵁ U) (x : Γ(T.S,U)) :
    S.S.germToFunctionField W (C.a.appLE U W hu x) = C.i (T.S.germToFunctionField U x) := by
  obtain ⟨y,hy⟩ := Classical.arbitrary W
  have hx : C.a y ∈ U := hu hy
  rw [← S.S.algebraMap_germ_eq_germToFunctionField hy,Scheme.Hom.appLE,CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply,← C.a.germ_stalkMap_apply U y hx]
  exact (C.compatible.germ y _).symm.trans
    (congrArg C.i (T.S.algebraMap_germ_eq_germToFunctionField hx _))

theorem prodRing (C : Product T P S) {U : T.S.Opens} [Nonempty U]
    {V : P.S.Opens} [Nonempty V] (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (u : Fin m → T.F) (v : Fin n → P.F)
    (hu : Set.range (fun y : Γ(T.S,U) => T.S.germToFunctionField U y) =
      ↑(Algebra.adjoin k (Set.range u)))
    (hv : Set.range (fun y : Γ(P.S,V) => P.S.germToFunctionField V y) =
      ↑(Algebra.adjoin k (Set.range v)))
    (a : Fin m) (b : Fin n) (ha : u a = 1) (hb : v b = 1)
    {W : S.S.Opens} [Nonempty W] (hw : W = C.a ⁻¹ᵁ U ⊓ C.b ⁻¹ᵁ V) :
    Set.range (fun y : Γ(S.S,W) => S.S.germToFunctionField W y) =
      ↑(Algebra.adjoin k (Set.range fun q : Fin m × Fin n => C.i (u q.1) * C.flip.i (v q.2))) := by
  let R := Algebra.adjoin k (Set.range fun q : Fin m × Fin n => C.i (u q.1) * C.flip.i (v q.2))
  let r := (S.S.germToFunctionField W).hom
  have hp := isPushout_appLE_of_isPullback C.prod (isAffineOpen_top _) hU
    (by simp) hV (by simp) hw
  have h₁ : Algebra.adjoin k (Set.range u) ≤ R.comap C.i := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact Algebra.subset_adjoin ⟨(j,b),by simp [hb]⟩
  have h₂ : Algebra.adjoin k (Set.range v) ≤ R.comap C.flip.i := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact Algebra.subset_adjoin ⟨(a,j),by simp [ha]⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨w,rfl⟩
    refine Extension.pushout_mem hp r R.toSubring (fun x => ?_) (fun x => ?_) w
    · change S.S.germToFunctionField W (C.a.appLE U W _ x) ∈ R
      rw [prodSec]
      exact h₁ (hu.le ⟨x,rfl⟩)
    change S.S.germToFunctionField W (C.flip.a.appLE V W _ x) ∈ R
    rw [prodSec C.flip (W := W) (U := V) (hw.le.trans inf_le_right) x]
    exact h₂ (hv.le ⟨x,rfl⟩)
  intro z hz
  change z ∈ R at hz
  change z ∈ r.range
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨j,l⟩,rfl⟩ := hz
    obtain ⟨x,hx⟩ := hu.ge (Algebra.subset_adjoin (Set.mem_range_self j))
    obtain ⟨y,hy⟩ := hv.ge (Algebra.subset_adjoin (Set.mem_range_self l))
    refine ⟨C.a.appLE U W (hw.le.trans inf_le_left) x *
      C.flip.a.appLE V W (hw.le.trans inf_le_right) y,?_⟩
    rw [map_mul]
    exact congrArg₂ (· * ·) ((prodSec C _ x).trans (congrArg C.i hx))
      ((prodSec C.flip _ y).trans (congrArg C.flip.i hy))
  | algebraMap c =>
    exact ⟨S.toSpec.appLE ⊤ W (by simp) ((Scheme.ΓSpecIso (.of k)).inv c),
      TopCat.Presheaf.germ_res_apply _ _ _ _ _⟩
  | add _ _ _ _ hx hy => exact r.range.add_mem hx hy
  | mul _ _ _ _ hx hy => exact r.range.mul_mem hx hy

end BCHM.BB.Products
end

/-! The external tensor products of the two embedding systems embed the product. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical Pointwise
universe u
namespace BCHM.BB.Products
open Session1 Line Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {T P S : Variety k} {m n : ℕ}
  {A : Divisor T} {B : Divisor P} {M L : Divisor S} {C : Product T P S}

def products (C : Product T P S) (A : Divisor T) (B : Divisor P) (d : ℕ) :
    Submodule k S.F :=
  (sections A d).map C.i.toLinearMap * (sections B d).map C.flip.i.toLinearMap

theorem products_mem {x : T.F} {z : P.F} {d : ℕ}
    (hx : x ∈ sections A d) (hz : z ∈ sections B d) :
    C.i x * C.flip.i z ∈ products C A B d :=
  Submodule.mul_mem_mul ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩

theorem external_section (h : Pull C.a C.i A M) (h' : Pull C.b C.flip.i B L)
    {x : T.F} {z : P.F} (hx : IsSection A ⊤ 1 x) (hz : IsSection B ⊤ 1 z) :
    IsSection (M+L) ⊤ 1 (C.i x * C.flip.i z) := by
  rw [mul_comm]
  simpa only [tensor,Fintype.sum_unique] using
    tensorSection h h' (v := fun _ : Unit => x) (w := fun _ => z) (fun _ => hx) (fun _ => hz)

set_option maxHeartbeats 1200000 in
theorem segre (h : Pull C.a C.i A M) (h' : Pull C.b C.flip.i B L)
    {x : Fin m → T.F} {z : Fin n → P.F} (hx : Embedding A x) (hz : Embedding B z) :
    CanEmbed (products C A B 1) (M+L) := by
  let e := Fintype.equivFin (Fin m × Fin n)
  let t := fun q : Fin m × Fin n => C.i (x q.1) * C.flip.i (z q.2)
  have ht (q) : t q ≠ 0 ∧ IsSection (M+L) ⊤ 1 (t q) :=
    ⟨mul_ne_zero ((map_ne_zero_iff _ C.i.injective).mpr (hx.2.1 q.1).1)
      ((map_ne_zero_iff _ C.flip.i.injective).mpr (hz.2.1 q.2).1),
      external_section h h' (hx.2.1 q.1).2 (hz.2.1 q.2).2⟩
  have gen (q) (y) : GeneratesAt (M+L) 1 (t q) y ↔
      GeneratesAt A 1 (x q.1) (C.a y) ∧ GeneratesAt B 1 (z q.2) (C.b y) :=
    genProduct h h' (hx.2.1 _).1 (hz.2.1 _).1 (hx.2.1 _).2 (hz.2.1 _).2 y
  refine ⟨_,t ∘ e.symm,⟨cartier_add h.target h'.target,fun i => ht _,fun y => ?_,fun l => ?_⟩,?_⟩
  · obtain ⟨a,ha⟩ := hx.2.2.1 (C.a y)
    obtain ⟨b,hb⟩ := hz.2.2.1 (C.b y)
    exact ⟨e (a,b),by simpa using (gen (a,b) y).mpr ⟨ha,hb⟩⟩
  · let q := e.symm l
    obtain ⟨U,hu,hU,ha,hu'⟩ := hx.2.2.2 q.1
    obtain ⟨V,hv,hV,hb,hv'⟩ := hz.2.2.2 q.2
    let W := C.a ⁻¹ᵁ U ⊓ C.b ⁻¹ᵁ V
    have hw : Nonempty W := by
      refine ⟨⟨genericPoint S.S,?_,?_⟩⟩
      · change C.a _ ∈ U
        rw [C.compatible.generic]
        exact (genericPoint_specializes _).mem_open U.isOpen (Classical.arbitrary U).property
      change C.flip.a _ ∈ V
      rw [C.flip.compatible.generic]
      exact (genericPoint_specializes _).mem_open V.isOpen (Classical.arbitrary V).property
    have haff : IsAffineOpen W := IsAffineOpen.inf_preimage_of_isPullback C.prod
      (isAffineOpen_top _) hU (by simp) hV (by simp) rfl
    refine ⟨W,hw,haff,fun y => ?_,?_⟩
    · exact (and_congr (ha _) (hb _)).trans (gen q y).symm
    rw [prodRing C hU hV (fun i => x i/x q.1) (fun j => z j/z q.2) hu' hv' q.1 q.2
      (div_self (hx.2.1 _).1) (div_self (hz.2.1 _).1) rfl]
    congr 2
    ext u
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨e p,by simp [t,q,map_div₀,div_mul_div_comm]⟩
    rintro ⟨p,rfl⟩
    exact ⟨e.symm p,by simp [t,q,map_div₀,div_mul_div_comm]⟩
  rintro _ ⟨p,rfl⟩
  exact products_mem (Submodule.subset_span (hx.2.1 (e.symm p).1).2)
    (Submodule.subset_span (hz.2.1 (e.symm p).2).2)
end BCHM.BB.Products
end

/-! Exact rank of the external tensor product system and eventual
surjectivity onto the full system. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Pointwise
universe u
namespace BCHM.BB.Products
open Session1 Line Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {T P S : Variety k} {m n : ℕ}
  {A : Divisor T} {B : Divisor P} {M L : Divisor S} {C : Product T P S}

theorem external_independent (C : Product T P S)
    {x : Fin m → T.F} {z : Fin n → P.F} (hx : LinearIndependent k x)
    (hz : LinearIndependent k z) :
    LinearIndependent k (fun q : Fin m × Fin n => C.i (x q.1) * C.flip.i (z q.2)) := by
  obtain ⟨Q⟩ := hasPrime C.dP
  refine Fintype.linearIndependent_iff.mpr fun c hc q => ?_
  let v := fun i => ∑ j, c (i,j) • z j
  have he : ∑ i, C.flip.i (v i) * C.i (x i) = 0 := by
    rw [Fintype.sum_prod_type] at hc
    refine Eq.trans ?_ hc
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold v
    rw [map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_mul_assoc,mul_comm]
  have hh : ∀ i, v i = 0 := by
    by_contra! hf
    exact C.independent Q hx v hf he
  exact Fintype.linearIndependent_iff.mp hz (fun j => c (q.1,j)) (hh q.1) q.2

theorem vector_span {F : Type u} [Field F] [Algebra k F] (U : Submodule k F) [Module.Finite k U]
    (i : F →ₐ[k] S.F) :
    U.map i.toLinearMap =
      Submodule.span k (Set.range fun j => i (Module.finBasis k U j)) := by
  let u := Module.finBasis k U
  have hu : Submodule.span k (Set.range fun j => (u j).val) = U := by
    rw [show (fun j => (u j).val) = U.subtype ∘ u from rfl,Set.range_comp,
      ← Submodule.map_span,u.span_eq,Submodule.map_top,Submodule.range_subtype]
  exact Eq.trans (congrArg (Submodule.map i.toLinearMap) hu.symm) (by
    rw [Submodule.map_span,← Set.range_comp]
    rfl)

theorem prodRank (C : Product T P S) (A : Divisor T) (B : Divisor P) (d : ℕ) :
    Module.finrank k (products C A B d) =
      Module.finrank k (sections A d) * Module.finrank k (sections B d) := by
  have : Module.Finite k (sections A d) := Module.Finite.of_fg
    (sections_finite C.nT (pointIso k) (pointProjective C.pT) A d)
  have : Module.Finite k (sections B d) := Module.Finite.of_fg
    (sections_finite C.nP (pointIso k) (pointProjective C.pP) B d)
  let U := sections A d
  let V := sections B d
  let x := U.subtype ∘ Module.finBasis k U
  let z := V.subtype ∘ Module.finBasis k V
  have hx : LinearIndependent k x :=
    (Module.finBasis k U).linearIndependent.map' U.subtype U.ker_subtype
  have hz : LinearIndependent k z :=
    (Module.finBasis k V).linearIndependent.map' V.subtype V.ker_subtype
  let t := fun q : Fin (Module.finrank k U) × Fin (Module.finrank k V) =>
    C.i (x q.1) * C.flip.i (z q.2)
  have he : products C A B d = Submodule.span k (Set.range t) := by
    rw [products,vector_span,vector_span,Submodule.span_mul_span]
    congr 1
    ext u
    constructor
    · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact ⟨(i,j),rfl⟩
    rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  rw [he,finrank_span_eq_card (external_independent C hx hz),Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]

theorem prodMul (C : Product T P S) (A : Divisor T) (B : Divisor P) :
    Multiplicative (fun n => (products C A B n : Set S.F)) := by
  constructor
  · change 1 ∈ products C A B 0
    simpa only [map_one,mul_one] using (products_mem (C := C) (A := A) (B := B) (d := 0)
      (x := 1) (z := 1) (Submodule.subset_span (Or.inr fun Q _ => by simp [ord]))
      (Submodule.subset_span (Or.inr fun Q _ => by simp [ord])))
  intro a b x hx y hy
  suffices h : products C A B a * products C A B b ≤ products C A B (a+b) from
    h (Submodule.mul_mem_mul hx hy)
  unfold products
  rw [mul_mul_mul_comm,← Submodule.map_mul,← Submodule.map_mul]
  exact Submodule.smul_mono (Submodule.map_mono (sections_mul _ _ _)) (Submodule.map_mono (sections_mul _ _ _))

end BCHM.BB.Products
end

/-! Compute the square of the external product from the two curve section counts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology Pointwise
universe u
namespace BCHM.BB.Products
open Session1 Line Bounded
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {T P S : Variety k} {m n : ℕ}
  {A : Divisor T} {B : Divisor P} {M L : Divisor S} {C : Product T P S}

private theorem nonnegative (hn : IsNormal T.S) (hp : IsHProjective T.toSpec)
    (hd : topologicalKrullDim T.S = 1) {x : Fin m → T.F} (he : Embedding A x) :
    0 ≤ total T A := by
  obtain ⟨i,_⟩ := he.2.2.1 (genericPoint T.S)
  obtain ⟨G,hG,_⟩ := principalExists (X := T) _ (he.2.1 i).1
  have hg : total T G = 0 := Dimension.CurveTheory.principalTotal hp hd hn hG
  have h : 0 ≤ G+A := by
    intro Q
    rw [Finsupp.zero_apply,Finsupp.add_apply,hG.2]
    simpa using (unroundedSectionTest _ _ _ _ (he.2.1 i).1).mp (he.2.1 i).2 Q trivial
  have hh : 0 ≤ total T (G+A) := Dimension.CurveTheory.totalNonneg h
  rwa [map_add,hg,zero_add] at hh

private theorem pushSections (h : Pull C.a C.i A M) (d : ℕ) (hd : 0 < d) :
    (sections A d).map C.i.toLinearMap ≤ sections (d • M) 1 := by
  rw [← section_scale,sections,Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨z,hz,rfl⟩
  exact (h.mul hd).section hz

theorem eventual_sharp (h : Pull C.a C.i A M) (h' : Pull C.b C.flip.i B L)
    {x : Fin m → T.F} {z : Fin n → P.F} (hx : Embedding A x) (hz : Embedding B z) :
    ∀ᶠ d : ℕ in atTop, hZero (d • (M+L)) = hZero (d • A) * hZero (d • B) := by
  let V (d : ℕ) : Set S.F := products C A B d
  have hv := embeddingProductsNormal V 1 C.normal (prodMul C A B)
    (fun d x hx y hy => ⟨(products C A B d).add_mem hx hy,
      fun c => (products C A B d).smul_mem c hx⟩) _ (segre h h' hx hz)
  filter_upwards [hv,eventually_gt_atTop 0] with d hd hd'
  rw [Nat.mul_one] at hd
  have he : sections (d • (M+L)) 1 = products C A B d := by
    refine le_antisymm (by rw [section_scale]; exact Submodule.span_le.mpr hd) ?_
    rw [smul_add]
    exact (Submodule.smul_mono (pushSections h d hd')
      (pushSections (C := C.flip) h' d hd')).trans (sections_add _ _)
  exact (congrArg (fun p : Submodule k S.F => Module.finrank k p) he).trans
    ((prodRank C A B d).trans (congrArg₂ (· * ·)
      (congrArg (fun p : Submodule k T.F => Module.finrank k p) (section_scale A d).symm)
      (congrArg (fun p : Submodule k P.F => Module.finrank k p) (section_scale B d).symm)))

theorem ample_of_embedding (hp : IsHProjective T.toSpec) {x : Fin m → T.F}
    (hx : Embedding A x) : AbsAmple A := by
  have h : AffineSystem A := by
    refine ⟨hx.1,fun y => ?_⟩
    obtain ⟨i,hi⟩ := hx.2.2.1 y
    obtain ⟨U,_,hu,hgen,_⟩ := hx.2.2.2 i
    exact ⟨_,U,(hgen y).mpr hi,(hx.2.1 i).1,(hx.2.1 i).2,hu,hgen⟩
  exact ⟨_,_,pointIso k,pointProjective hp,ampleOfCartier (amplePower
    ⟨1,one_pos,by rwa [one_smul]⟩ hx.1)⟩

theorem product_square_embedding (I : IntersectionForm S 2)
    (h : Pull C.a C.i A M) (h' : Pull C.b C.flip.i B L)
    {x : Fin m → T.F} {z : Fin n → P.F} (hx : Embedding A x) (hz : Embedding B z) :
    I.value (fun _ => M+L) = 2 * total T A * total P B := by
  obtain ⟨r,t,ht,_⟩ := segre h h' hx hz
  have h₁ := I.normalized (M+L) ht.1 (ample_of_embedding C.projective ht)
  have h₂ := curve_size C.nT C.pT C.dT _ hx.1 (nonnegative C.nT C.pT C.dT hx)
  have h₃ := curve_size C.nP C.pP C.dP _ hz.1 (nonnegative C.nP C.pP C.dP hz)
  apply tendsto_nhds_unique h₁
  apply ((h₂.const_mul 2).mul h₃).congr'
  filter_upwards [eventual_sharp h h' hx hz] with d hd
  rw [hd,Nat.cast_mul]
  norm_num [Nat.factorial]
  ring

end BCHM.BB.Products
end
