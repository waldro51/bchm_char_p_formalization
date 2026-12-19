module

public import BCHM.Session4.ExPullback
public import BCHM.Session5.IntersectionVariation
public import BCHM.Session5.MovAsymptotic
public import BCHM.Session5.MovCut
public import BCHM.Session5.MovField
public import BCHM.Session5.MovJet
public import BCHM.Session5.MovNefTop
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomial bounded on a ray is constant. Applied to the difference
of top powers, this turns the jet bound into an exact formula. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.MovingTop
open Session1
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}

private inductive Poly : (ℝ → ℝ) → Prop
  | const (a : ℝ) : Poly (fun _ => a)
  | step {g : ℝ → ℝ} (a : ℝ) (hg : Poly g) : Poly (fun x => a+x*g x)

private theorem Poly.plusConst {f : ℝ → ℝ} (h : Poly f) (b : ℝ) : Poly (fun x => f x + b) := by
  cases h with
  | const a => exact .const _
  | @step g a hg => simpa only [add_right_comm a] using Poly.step (a+b) hg

private theorem Poly.add {f g : ℝ → ℝ} (h : Poly f) (e : Poly g) : Poly (fun x => f x + g x) := by
  induction h generalizing g with
  | const a => simpa only [add_comm a] using e.plusConst a
  | @step f a hf ih =>
    cases e with
    | const b => exact (Poly.step a hf).plusConst b
    | @step g b hg =>
      have h : (fun x => (a+x*f x)+(b+x*g x)) = fun x => a+b+x*(f x+g x) := by funext x; ring
      rw [h]
      exact .step _ (ih hg)

private theorem Poly.bounded {f : ℝ → ℝ} (h : Poly f)
    (c : ℝ) (hc : ∀ᶠ m : ℕ in atTop, |f m| ≤ c) :
    ∀ s, f s = f 0 := by
  induction h generalizing c with
  | const a => exact fun _ => rfl
  | @step f a hf ih =>
    have hb : ∀ᶠ m : ℕ in atTop, (m:ℝ) * |f m| ≤ c + |a| := by
      filter_upwards [hc] with m hm
      rw [← abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),← abs_mul,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      simpa only [add_sub_cancel_left] using
        (abs_sub (a+(m:ℝ)*f m) a).trans (add_le_add_left hm _)
    have hb' : ∀ᶠ m : ℕ in atTop, |f m| ≤ c + |a| := by
      filter_upwards [hb,eventually_ge_atTop 1] with m hm hm'
      exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hm')).trans hm
    have he := ih _ hb'
    have hz : f 0 = 0 := by
      by_contra hn
      obtain ⟨n,h₁,h₂⟩ := (hb.and (tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop ((c + |a|) / |f 0|)))).exists
      rw [he] at h₁
      exact h₁.not_gt ((div_lt_iff₀ (abs_pos.mpr hn)).mp h₂)
    intro s
    simp only [he s,hz,mul_zero]

private theorem polyInsert (I : IntersectionForm X n) (S : Finset (Fin n))
    (D : Divisor X) (hd : RCartier D) (A : Fin n → Divisor X) (ha : ∀ i, RCartier (A i)) :
    Poly fun t => I.value fun i => if i ∈ S then A i + t • D else A i := by
  induction S using Finset.induction_on generalizing A with
  | empty => simpa only [Finset.notMem_empty,ite_false] using Poly.const (I.value A)
  | @insert i S hi ih =>
    let B (t : ℝ) := fun j => if j ∈ S then A j + t • D else A j
    let C := Function.update A i D
    let E (t : ℝ) := fun j => if j ∈ S then C j + t • D else C j
    have hB (t : ℝ) (j) : RCartier (B t j) := by
      unfold B
      split
      · exact realAdd (ha _) (realSmul hd _)
      exact ha _
    have hC (j) : RCartier (C j) := by
      by_cases e : j = i
      · simpa [C,e] using hd
      simpa [C,e] using ha j
    have he : (fun t : ℝ => I.value fun j => if j ∈ insert i S then A j + t • D else A j) =
        (fun t => I.value (B t) + t * I.value (E t)) := by
      funext t
      have h₁ : Function.update (B t) i (A i) = B t := by
        rw [show A i = B t i by simp [B,hi],Function.update_eq_self]
      have h₂ : Function.update (B t) i D = E t := by
        funext j
        by_cases e : j = i <;> simp [e,B,E,C,hi]
      have h₃ : Function.update (B t) i (A i+t • D) =
          (fun j => if j ∈ insert i S then A j + t • D else A j) := by
        funext j
        by_cases e : j = i <;> simp [e,B]
      rw [← h₃,I.linear (B t) i _ _ _ (hB t) (ha i) hd,h₁,h₂]
    rw [he]
    have hstep : Poly (fun t => t * I.value (E t)) := by
      simpa only [zero_add] using Poly.step 0 (ih C hC)
    exact (ih A ha).add hstep

private theorem polyPow (n : ℕ) (a : ℝ) : Poly (fun t => t^n * a) := by
  induction n with
  | zero => simpa using Poly.const a
  | succ n ih => simpa only [zero_add,pow_succ',mul_assoc] using Poly.step 0 ih

theorem boundedLoss (I : IntersectionForm X n) (hn : 0 < n)
    {D F : Divisor X} (hd : RCartier D) (hf : RCartier F) (c : ℝ)
    (h : ∀ᶠ m : ℕ in atTop,
      |I.value (fun _ => F + (m:ℝ) • D) - (m:ℝ)^n * I.value (fun _ => D)| ≤ c) :
    ∀ t : ℝ, I.value (fun _ => F + t • D) =
      I.value (fun _ => F) + t^n * I.value (fun _ => D) := by
  have hp : Poly fun t : ℝ => I.value (fun _ => F+t • D) -
      t^n * I.value (fun _ => D) := by
    simpa only [Finset.mem_univ,ite_true,mul_neg,sub_eq_add_neg] using
      (polyInsert I Finset.univ D hd (fun _ => F) (fun _ => hf)).add
        (polyPow n (-I.value (fun _ => D)))
  intro t
  apply sub_eq_iff_eq_add.mp
  simpa only [zero_smul,add_zero,zero_pow hn.ne',zero_mul,sub_zero] using hp.bounded c h t

theorem correction (I : IntersectionForm X n)
    {D F : Divisor X} (hd : RCartier D) (hf : RCartier F)
    (he : ∀ t : ℝ, I.value (fun _ => F + t • D) =
      I.value (fun _ => F) + t^n * I.value (fun _ => D)) (r : ℝ) (hr : r ≠ 0) :
    I.value (fun _ => D + r • F) =
      I.value (fun _ => D) + r^n * I.value (fun _ => F) := by
  have hs := scale I (realAdd hf (realSmul hd r⁻¹)) r
  simp only [smul_add,smul_inv_smul₀ hr,add_comm (r • F) D] at hs
  rw [hs,he,inv_pow,mul_add,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr),one_mul,add_comm]

end BCHM.NV.MovingTop
end

/-! On a point blowup the loss of sections is bounded by the local jet
length, uniformly in the pullback divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing Module
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
open BB Growth Session1
variable {k : Type u} [Field k] {W X : Variety k}
attribute [local instance] Variety.scalars

def Exceptional (a : Modification W X) (x : X.S) (F : Divisor W) : Prop :=
  0 ≤ F ∧ ∀ P : Prime W, F P ≠ 0 → a.f P.val = x ∧ ∃ t : W.S.presheaf.stalk P.val,
    t ≠ 0 ∧ F P = (ord P (algebraMap _ W.F t) : ℝ) ∧
    (maximalIdeal (X.S.presheaf.stalk (a.f P.val))).map (a.f.stalkMap P.val).hom ≤
      Ideal.span {t}

def pullEquiv (a : Modification W X) : X.F ≃ₐ[k] W.F :=
  AlgEquiv.ofCommutes a.pull (NR.fieldCompatibility a.projective.2 a.generic)

theorem pullSection (hx : IsNormal X.S) (a : Modification W X) {D : Divisor X} {G : Divisor W}
    (h : PullsTo a D G) {s : X.F} (hs : s ≠ 0) (hs' : s ∈ sectionSpace hx D) (P : Prime W) :
    0 ≤ (ord P (a.pull s) : ℝ) + G P := by
  obtain ⟨H,hH,-⟩ := principalExists s hs
  have hq : EquationOn H ⊤ s := ⟨hs,fun Q _ => hH.2 Q⟩
  have he : 0 ≤ H + (1:ℝ) • D := by
    intro Q
    simpa [hH.2] using (sectionTest hx hs).mp hs' Q
  simpa only [one_mul] using ((hq.pullCoeff a P trivial).add_smul (h P) 1).nonneg hx he

theorem loseAtPoint (hx : IsNormal X.S) (hw : IsNormal W.S) (a : Modification W X)
    {D : Divisor X} {G F : Divisor W} {x : X.S} (hxD : x ∉ support D)
    (h : PullsTo a D G) (he : Exceptional a x F) (m : ℕ)
    {s : X.F} (hs' : s ∈ sectionSpace hx D)
    (d : X.S.presheaf.stalk x) (hd : d ∈ maximalIdeal _ ^ m)
    (hsd : algebraMap _ X.F d = s) :
    a.pull s ∈ sectionSpace hw (G - m • F) := by
  by_cases hs : s = 0
  · rw [hs,map_zero]
    exact Submodule.zero_mem _
  have hs0 := (map_ne_zero_iff _ a.pull.injective).mpr hs
  apply (sectionTest hw hs0).mpr
  intro P
  by_cases hF : F P = 0
  · simpa [hF] using pullSection hx a h hs hs' P
  obtain ⟨hxP,t,ht,hPt,hle⟩ := he.2 P hF
  subst x
  have hg : G P = 0 := by
    have ho : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
    let O : X.S.Opens := ⟨_,ho.isOpen_compl⟩
    have hh : PullbackCoeff a D P 0 :=
      ⟨O,0,Fin.elim0,Fin.elim0,hxD,fun i => Fin.elim0 i,
        fun Q hQ => by
          simp only [Finset.univ_eq_empty,Finset.sum_empty]
          exact Classical.byContradiction fun hn => hQ (Set.mem_iUnion₂.mpr
            ⟨Q,Finsupp.mem_support_iff.mpr hn,subset_closure (Set.mem_singleton _)⟩),by simp⟩
    exact (h P).unique hh hx
  have hm : a.f.stalkMap P.val d ∈ (Ideal.span {t})^m := by
    apply Ideal.pow_right_mono hle m
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hd
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm
  obtain ⟨v,hv⟩ := hm
  have e := a.pull_stalk P.val d
  rw [hsd,hv,map_mul,map_pow] at e
  have hv0 : v ≠ 0 := by
    intro h
    rw [h,map_zero,mul_zero] at e
    exact hs0 e.symm
  have ht0 := Scheme.algebraMap_functionField_ne_zero ht
  have hv' := Scheme.algebraMap_functionField_ne_zero hv0
  have hpos := Scheme.ord_algebraMap_nonneg (X := W.S) (x := P.val) hv0
  rw [← e,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,hg,hPt,ord,ord,
    Scheme.ord_mul (pow_ne_zero _ ht0) hv',Scheme.ord_pow]
  push_cast
  linarith [show (0:ℝ) ≤ (Scheme.ord (algebraMap _ W.F v) P.val : ℝ) from by exact_mod_cast hpos]

theorem hZero_push_le (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hfin : FiniteSections hx) (a : Modification W X)
    {D : Divisor X} {G H : Divisor W} (h : PullsTo a D G) (hle : H ≤ G) :
    hZero H ≤ hZero D := by
  rw [dim_eq hw,dim_eq hx]
  have := hfin D
  have hc (t : W.F) (ht : t ∈ sectionSpace hw H) :
      (pullEquiv a).symm t ∈ sectionSpace hx D := by
    obtain ⟨s,rfl⟩ := (pullEquiv a).surjective t
    rw [AlgEquiv.symm_apply_apply]
    by_cases hs : s = 0
    · rw [hs]
      exact Submodule.zero_mem _
    have hs' := (map_ne_zero_iff _ a.pull.injective).mpr hs
    apply (sectionTest hx hs).mpr
    intro P
    obtain ⟨Q,hq⟩ := liftPrime a hx P
    have hq' := (sectionTest hw hs').mp ht Q
    rw [a.ord_pull hx hw Q P hq] at hq'
    exact hq'.trans (add_le_add_right ((hle Q).trans_eq (h.pushesTo hx hw P Q hq)) _)
  let f := ((pullEquiv a).symm.toLinearMap.comp
    (sectionSpace hw H).subtype).codRestrict (sectionSpace hx D) (fun t => hc _ t.property)
  exact LinearMap.finrank_le_finrank_of_injective (f := f)
    (fun x y h => Subtype.ext ((pullEquiv a).symm.injective (congrArg Subtype.val h)))

theorem jetLoss [IsAlgClosed k] (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hp : IsHProjective X.toSpec) (hfin : FiniteSections hx) (hfin' : FiniteSections hw)
    (a : Modification W X) {D : Divisor X} {G F : Divisor W} {x : X.S}
    (hcl : IsClosed ({x} : Set X.S)) (hxD : x ∉ support D)
    (h : PullsTo a D G) (he : Exceptional a x F) (m : ℕ) :
    hZero D ≤ jetLength (X.S.presheaf.stalk x) m + hZero (G - m • F) := by
  let R := X.S.presheaf.stalk x
  let g := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop
  let : Algebra k R := (g ≫ X.S.presheaf.germ ⊤ x trivial).hom.toAlgebra
  have hlen : Module.length k (ResidueField R) = 1 := by
    have := isProper_of_isProjectiveMorphism X.toSpec hp
    have : Module.Finite k (ResidueField R) := residueFinite X x hcl
    rw [Module.length_eq_finrank,
      Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral]
    rfl
  let S := sectionSpace hx D
  have hex (t : S) : ∃ u : R, algebraMap R X.F u = t.val := by
    by_cases ht : t.val = 0
    · exact ⟨0,by rw [map_zero,ht]⟩
    have ho : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
    let O : X.S.Opens := ⟨_,ho.isOpen_compl⟩
    apply germ_of_order_nonneg hx (show x ∈ O from hxD) t.val
    intro P hP
    have hz : D P = 0 := by
      by_contra hn
      exact hP (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,subset_closure (Set.mem_singleton _)⟩)
    have hh := (sectionTest hx ht).mp t.property P
    rw [hz,add_zero] at hh
    exact_mod_cast hh
  choose z hz using hex
  have hinj := FaithfulSMul.algebraMap_injective R X.F
  let l : S →ₗ[k] R :=
    { toFun := z
      map_add' := fun t u => hinj (by rw [hz,map_add,hz,hz,Submodule.coe_add])
      map_smul' := fun c t => hinj (by
        change algebraMap R X.F (z (c • t)) = algebraMap R X.F (c • z t)
        have hsc : algebraMap R X.F (algebraMap k R c) = algebraMap k X.F c :=
          X.S.algebraMap_germ_eq_germToFunctionField (show x ∈ (⊤ : X.S.Opens) from trivial)
            (g c)
        rw [hz,Algebra.smul_def, map_mul, hsc, hz, Submodule.coe_smul_of_tower,Algebra.smul_def]) }
  let J := maximalIdeal R ^ m
  let p := (J.mkQ.restrictScalars k).comp l
  have := hfin D
  have hi := hfin' (G - m • F)
  have hker (t : LinearMap.ker p) : (pullEquiv a) t.val.val ∈ sectionSpace hw (G - m • F) :=
    loseAtPoint hx hw a hxD h he m t.val.property (z t.val)
      ((Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp t.property)) (hz t.val)
  let f := ((pullEquiv a).toLinearMap.comp (S.subtype.comp (LinearMap.ker p).subtype)).codRestrict
    (sectionSpace hw (G - m • F)) hker
  rw [dim_eq hx,dim_eq hw,← p.finrank_range_add_finrank_ker]
  refine Nat.add_le_add ?_ (LinearMap.finrank_le_finrank_of_injective (f := f)
    (fun x y h => Subtype.ext (Subtype.ext ((pullEquiv a).injective (congrArg Subtype.val h)))))
  have hle := Module.length_le_of_injective (LinearMap.range p).subtype
    (Submodule.subtype_injective _)
  rw [Module.length_eq_finrank k (LinearMap.range p),
    length_over_field k R hlen (R ⧸ J) (jet_finite_length R m)] at hle
  have hn := Module.length_ne_top_iff.mpr (jet_finite_length R m)
  simpa [jetLength,J,R] using ENat.toNat_le_toNat hle hn

end BCHM.NV.MovingJet
end

/-! The exceptional top self-intersection is independent of the higher
modification. Its mixed terms with classes pulled back from the base vanish
by the uniform bound on losses of sections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.MovingJet
open Session1 Growth MovingTop
variable {k : Type u} [Field k] [IsAlgClosed k] {W X : Variety k} {n : ℕ}
variable {x : X.S} {a : Modification W X} {G F : Divisor W} {D : Divisor X}

theorem avoidsSmul {t : ℝ} (h : x ∉ support D) : x ∉ support (t • D) := by
  intro h'
  obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp h'
  refine h (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr ?_,hx⟩)
  exact fun he => Finsupp.mem_support_iff.mp hP (by simp [he])

theorem absGrowth (hn : 0 < n) (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X n) {A : Divisor X} (ha : AbsAmple A) (hd : AbsNef D) :
    Tendsto (fun m : ℕ => (n.factorial : ℝ) * hZero (m • D) / (m : ℝ)^n)
      atTop (𝓝 (I.value (fun _ => D))) := by
  obtain ⟨_,hb,hg⟩ := geometricInput hx hp I.dimension
  have h := (converges hg hb D).const_mul (n.factorial : ℝ)
  rw [← nefTop hx I (volumeSpec hn hx hp I.dimension) hd ha]
  simpa only [rate,mul_div_assoc] using h

theorem pullNefAll (hx : IsNormal X.S) (hy : IsNormal W.S)
    {D : Divisor X} (hd : AbsNef D) (he : RCartier G) (h : PullsTo a D G) : AbsNef G := by
  refine ⟨he,fun C => ?_⟩
  rcases restrictDegree hx hy a.f a.projective.2
    (properToRestricts (Resolution.surjective a) hx (pullProper a hx hy hd.1 h)) C with h'|⟨B,-,h'⟩
  · exact h'.ge
  exact (hd.2 B).trans_eq h'.symm

open BB
attribute [local instance] Variety.scalars

theorem hZero_pull (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hfin : FiniteSections hx) (hfin' : FiniteSections hw) (h : PullsTo a D G) :
    hZero G = hZero D := by
  refine le_antisymm (hZero_push_le hx hw hfin a h le_rfl) ?_
  rw [dim_eq hw,dim_eq hx]
  have := hfin' G
  have hc (t : X.F) (ht : t ∈ sectionSpace hx D) :
      pullEquiv a t ∈ sectionSpace hw G := by
    by_cases hs : t = 0
    · rw [hs,map_zero]
      exact Submodule.zero_mem _
    have hs' := (map_ne_zero_iff _ (pullEquiv a).injective).mpr hs
    exact (sectionTest hw hs').mpr (pullSection hx a h hs ht)
  let f := ((pullEquiv a).toLinearMap.comp
    (sectionSpace hx D).subtype).codRestrict (sectionSpace hw G) (fun t => hc _ t.property)
  exact LinearMap.finrank_le_finrank_of_injective (f := f)
    (fun x y h => Subtype.ext ((pullEquiv a).injective (congrArg Subtype.val h)))

theorem pullTop (hn : 0 < n)
    (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hw : IsNormal W.S) (hw' : IsHProjective W.toSpec)
    (I : IntersectionForm X n) (J : IntersectionForm W n)
    (hd : AbsNef D) (hg : AbsNef G) (h : PullsTo a D G) :
    J.value (fun _ => G) = I.value (fun _ => D) := by
  obtain ⟨A,ha⟩ := ampleWitness hx hp
  obtain ⟨B,hb⟩ := ampleWitness hw hw'
  have hfin := (geometricInput hx hp I.dimension).1
  have hfin' := (geometricInput hw hw' J.dimension).1
  apply tendsto_nhds_unique (absGrowth hn hw hw' J hb hg)
  apply (absGrowth hn hx hp I ha hd).congr'
  filter_upwards with m
  have ht : PullsTo a (m • D) (m • G) := by
    simpa only [Nat.cast_smul_eq_nsmul] using Session4.pullsSmul a h (m:ℝ)
  rw [hZero_pull hx hw hfin hfin' ht]

theorem estimatedCorrection (hn : 0 < n)
    (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hw : IsNormal W.S) (hw' : IsHProjective W.toSpec)
    (I : IntersectionForm X n) (J : IntersectionForm W n)
    {A : Divisor X} {B : Divisor W} (ha : AbsAmple A) (hb : AbsAmple B)
    (hcl : IsClosed ({x} : Set X.S)) (hxD : x ∉ support D)
    (h : PullsTo a D G) (he : Exceptional a x F)
    (hd : AbsNef D) (hg : AbsNef (G-F)) {v : ℝ} (hv : JetBound X x n 1 v) :
    J.value (fun _ => G-F) ≤ I.value (fun _ => D) ∧
      I.value (fun _ => D) ≤ J.value (fun _ => G-F) + v := by
  have hfin := (geometricInput hx hp I.dimension).1
  have hfin' := (geometricInput hw hw' J.dimension).1
  have hl := absGrowth hn hx hp I ha hd
  have hr := absGrowth hn hw hw' J hb hg
  have hu (m : ℕ) : PullsTo a (m • D) (m • G) := by
    simpa only [Nat.cast_smul_eq_nsmul] using Session4.pullsSmul a h (m:ℝ)
  constructor
  · apply le_of_tendsto_of_tendsto hr hl
    filter_upwards with m
    change (n.factorial : ℝ) * hZero (m • (G-F)) / (m : ℝ)^n ≤ _
    rw [smul_sub]
    have he' : hZero (m • G - m • F) ≤ hZero (m • D) :=
      hZero_push_le hx hw hfin a (hu m) (sub_le_self _ (smul_nonneg (Nat.zero_le _) he.1))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast he') (Nat.cast_nonneg _)) (by positivity)
  apply le_of_tendsto_of_tendsto hl (hr.add_const v)
  filter_upwards [hv,eventually_gt_atTop 0] with m hm hm'
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm'
  have hmx : x ∉ support (m • D) := by
    simpa only [Nat.cast_smul_eq_nsmul] using avoidsSmul (t := (m:ℝ)) hxD
  have he' := jetLoss hx hw hp hfin hfin' a hcl hmx (hu m) he m
  rw [Nat.mul_one] at hm
  rw [← smul_sub] at he'
  change (n.factorial : ℝ) * hZero (m • D) / (m:ℝ)^n ≤
    (n.factorial : ℝ) * hZero (m • (G-F)) / (m:ℝ)^n + v
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (m:ℝ)^n),add_mul,
    div_mul_cancel₀ _ (by positivity)]
  have hcast : (hZero (m • D) : ℝ) ≤ jetLength (X.S.presheaf.stalk x) m +
      (hZero (m • (G-F)) : ℝ) := by exact_mod_cast he'
  linarith [mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg n.factorial)]

theorem boundedCorrection (hn : 0 < n)
    (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hw : IsNormal W.S) (hw' : IsHProjective W.toSpec)
    (I : IntersectionForm X n) (J : IntersectionForm W n)
    {A : Divisor X} {B : Divisor W} (ha : AbsAmple A) (hb : AbsAmple B)
    (hcl : IsClosed ({x} : Set X.S)) (hxD : x ∉ support D)
    (h : PullsTo a D G) (he : Exceptional a x F) (hf : RCartier F)
    (hd : AbsNef D) (hg : AbsNef (G-F)) :
    ∃ v : ℝ, ∀ᶠ m : ℕ in atTop,
      J.value (fun _ => -F + (m:ℝ) • G) ≤ (m:ℝ)^n * J.value (fun _ => G) ∧
      (m:ℝ)^n * J.value (fun _ => G) ≤ J.value (fun _ => -F + (m:ℝ) • G) + v := by
  have hnG := pullNefAll hx hw hd (by simpa using realAdd hg.1 hf) h
  obtain ⟨v,hv⟩ := existsBound I.dimension x (Nat.zero_lt_succ 0)
  have eq := pullTop hn hx hp hw hw' I J hd hnG h
  refine ⟨v,?_⟩
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : AbsNef ((m:ℝ) • D) := by
    refine ⟨realSmul hd.1 _,fun C => ?_⟩
    rw [degree_smul hx C hd.1]
    exact mul_nonneg (Nat.cast_nonneg _) (hd.2 C)
  have h₂ : AbsNef ((m:ℝ) • G - F) := by
    rw [show (m:ℝ) • G - F = (G-F) + ((m:ℝ)-1) • G by
      rw [sub_smul,one_smul]; abel]
    refine ⟨realAdd hg.1 (realSmul hnG.1 _),fun C => ?_⟩
    rw [linearDegree hw C _ _ _ hg.1 hnG.1]
    exact add_nonneg (hg.2 C) (mul_nonneg (sub_nonneg.mpr hm0) (hnG.2 C))
  obtain ⟨h₁,h₂⟩ := estimatedCorrection hn hx hp hw hw' I J ha hb hcl (avoidsSmul hxD)
    (Session4.pullsSmul a h (m:ℝ)) he h₁ h₂ hv
  rw [scale I hd.1] at h₁ h₂
  rw [eq,show -F + (m:ℝ) • G = (m:ℝ) • G - F from (sub_eq_neg_add ..).symm]
  exact ⟨h₁,h₂⟩

theorem exactCorrection (hn : 0 < n)
    (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hw : IsNormal W.S) (hw' : IsHProjective W.toSpec)
    (I : IntersectionForm X n) (J : IntersectionForm W n)
    {A : Divisor X} {B : Divisor W} (ha : AbsAmple A) (hb : AbsAmple B)
    (hcl : IsClosed ({x} : Set X.S)) (hxD : x ∉ support D)
    (h : PullsTo a D G) (he : Exceptional a x F) (hf : RCartier F)
    (hd : AbsNef D) (hg : AbsNef (G-F)) :
    J.value (fun _ => G-F) = I.value (fun _ => D) + J.value (fun _ => -F) := by
  have hG : RCartier G := by simpa using realAdd hg.1 hf
  have hnG := pullNefAll hx hw hd hG h
  have eq := pullTop hn hx hp hw hw' I J hd hnG h
  obtain ⟨v,hv⟩ := boundedCorrection hn hx hp hw hw' I J ha hb hcl hxD h he hf hd hg
  have h' := boundedLoss J hn hG (show RCartier (-F) by simpa using realSmul hf (-1)) v (by
    filter_upwards [hv] with m hm
    rw [abs_of_nonpos (sub_nonpos.mpr hm.1)]
    linarith [hm.2])
  simpa only [one_smul,one_pow,one_mul,eq,neg_add_eq_sub,add_comm (J.value (fun _ => -F))]
    using h' 1

end BCHM.NV.MovingJet
end

/-! If the correction vanished then both the first and second
polarizations at an ample class upstairs would vanish. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.MovingTop
open Session1 Increment
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}

theorem zeroDerivative (f : ℝ → ℝ) (hf : Continuous f) (h : ∀ t : ℝ, t * f t = 0) : f 0 = 0 := by
  by_contra hne
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≠ 0 :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun hf continuous_const).mem_nhds hne)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (hp.and h').exists
  exact mul_ne_zero (show 0 < t from ht).ne' ht' (h t)

theorem trivialVariation (I : IntersectionForm X (n+1)) {D F : Divisor X}
    (hd : RCartier D) (hf : RCartier F)
    (he : ∀ t : ℝ, I.value (fun _ => D+t • F) = I.value (fun _ => D)) :
    q I F D = 0 := by
  obtain ⟨g,hg,hg',h⟩ := expandTop I hf hd
  have hzero := zeroDerivative g hg (fun t => by
    have e := h t
    rw [he] at e
    exact (add_eq_left.mp e.symm))
  rw [hg'] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by positivity)

theorem trivialCorrection [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) {D F : Divisor X}
    (hd : RCartier D) (hf : RCartier F)
    (he : ∀ t : ℝ, I.value (fun _ => D+t • F) = I.value (fun _ => D))
    (ha : AbsAmple D) (hc : Cartier D) : AbsTrivial F := by
  have hzero := trivialVariation I hd hf he
  have hz (r : ℝ) : q I F (D+r • F) = 0 := by
    apply trivialVariation I (realAdd hd (realSmul hf _)) hf
    intro t
    rw [add_assoc D,← add_smul,he,he]
  have h₁ : I.pair D D F = 0 := by
    rw [I.pair_comm D D F]
    have e : (Fin.cons D (fun _ : Fin n => D)) = (fun _ : Fin (n+1) => D) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [IntersectionForm.pair,e]
    exact hzero
  obtain ⟨g,hg,hg',h⟩ := expandQ I hf hd hf
  have h₂ := zeroDerivative g hg (fun t => by
    have e := h t
    rw [hz,hzero,zero_add] at e
    exact e.symm)
  rw [hg'] at h₂
  exact (numericalIndex hx hp I D F ha hc hf h₁).2.mp
    ((mul_eq_zero.mp h₂).resolve_left (by positivity))

theorem strictCorrection [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) {D F : Divisor X}
    (hd : RCartier D) (hf : RCartier F)
    (ha : AbsAmple (D + F)) (hc : Cartier (D + F)) (hn : ¬ AbsTrivial F)
    (h : ∃ c : ℝ, ∀ᶠ m : ℕ in atTop,
      I.value (fun _ => F + (m:ℝ) • D) ≤ (m:ℝ)^(n+2) * I.value (fun _ => D) ∧
      (m:ℝ)^(n+2) * I.value (fun _ => D) ≤ I.value (fun _ => F + (m:ℝ) • D) + c) :
    I.value (fun _ => F) < 0 := by
  obtain ⟨c,hc'⟩ := h
  have he := boundedLoss I (Nat.zero_lt_succ _) hd hf c (by
    filter_upwards [hc'] with m hm
    rw [abs_of_nonpos (sub_nonpos.mpr hm.1)]
    linarith [hm.2])
  obtain ⟨m,hm,-⟩ := hc'.exists
  rw [he] at hm
  have hnon : I.value (fun _ => F) ≤ 0 := by linarith
  refine lt_of_le_of_ne hnon (fun hz => hn ?_)
  have he' (r : ℝ) : I.value (fun _ => D+r • F) = I.value (fun _ => D) := by
    by_cases h : r = 0
    · simp [h]
    rw [correction I hd hf he r h,hz,mul_zero,add_zero]
  apply trivialCorrection hx hp I (realAdd hd hf) hf _ ha hc
  intro t
  rw [add_assoc D,show F + t • F = (1+t) • F by rw [add_smul,one_smul],he']
  simpa only [one_smul] using (he' 1).symm

end BCHM.NV.MovingTop
end
