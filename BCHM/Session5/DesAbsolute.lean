module

public import BCHM.Session5.DesDefect
public import BCHM.Session5.IntersectionVariation
public import BCHM.Session5.DesMargin
import BCHM.Session1.RealDegree
import BCHM.Session4.DirAmple
import BCHM.Bridge
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import BCHM.Session5.AmpleSums
import BCHM.Session2.Sections
import BCHM.Session5.MovEffective
import Mathlib.Tactic.Abel

/-! A period admitting sections avoiding any prescribed finite list of primes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Increment
open BB Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}

lemma period (hx : IsNormal X.S) {B : Divisor X} (ha : AbsAmple B) (hc : Cartier B) :
    ∃ r : ℕ, 0 < r ∧ ∀ (m : ℕ) (S : Finset (Prime X)), ∃ t, t ≠ 0 ∧
      IsSection ((m*r) • B) ⊤ 1 t ∧ ∀ P ∈ S, (ord P t : ℝ) + ((m*r) • B) P = 0 := by
  obtain ⟨U,π,hi,hπ,ha⟩ := ha
  have := IsAffine.of_isIso U.toSpec
  let V : U.S.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  obtain ⟨r,hr,hg⟩ := clearSemiample hπ hx B ⟨1,one_pos,by simpa⟩
    (Directed.semiample_of_ample hx B ha)
  refine ⟨r,hr,fun m S => ?_⟩
  rw [mul_smul]
  have h := generatedNat hg m
  exact avoiding hx h.1 (fun x => h.2 V x trivial) S

end BCHM.NV.Increment
end

/-! An effective divisor has greater mixed degree against a larger
polarization. First compare top powers by the growth of sections, then
vary the polarization to extract the mixed term. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {n : ℕ}
variable {A B E : Divisor X}

lemma absScale (ha : AbsAmple A) {t : ℝ} (ht : 0 < t) : AbsAmple (t • A) := by
  obtain ⟨U,f,hi,hf,h⟩ := ha
  exact ⟨U,f,hi,hf,scalePositive h ht⟩

lemma absNat (ha : AbsAmple A) {m : ℕ} (hm : 0 < m) : AbsAmple (m • A) := by
  simpa only [Nat.cast_smul_eq_nsmul] using absScale ha (show 0 < (m : ℝ) by exact_mod_cast hm)

lemma eventuallyShift (hx : IsNormal X.S) (ha : AbsAmple A) (he : RCartier E) :
    ∀ᶠ m : ℕ in atTop, AbsAmple (m • A + E) := by
  obtain ⟨U,f,hi,hf,h⟩ := ha
  obtain ⟨ε,hε,hopen⟩ := ampleOpen f hf hx A E h he
  have hlim : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hlim.abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < ε by simpa))] with m hm hl
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h' := scalePositive (hopen _ hl) hm'
  rw [smul_add,smul_inv_smul₀ hm'.ne',Nat.cast_smul_eq_nsmul] at h'
  exact ⟨U,f,hi,hf,h'⟩

private lemma topComparison (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X n) (ha : AbsAmple A) (hb : AbsAmple B)
    (hab : AbsAmple (A+B)) (hae : AbsAmple (A+E)) (habe : AbsAmple (A+B+E))
    (ca : Cartier A) (cb : Cartier B) (ce : Cartier E) (he : 0 ≤ E) :
    I.value (fun _ => A+E) + I.value (fun _ => A+B) ≤
      I.value (fun _ => A+B+E) + I.value (fun _ => A) := by
  obtain ⟨r,hr,h⟩ := period hx hb cb
  have hlim : Tendsto (fun m : ℕ => m*r) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hr) tendsto_id
  apply le_of_tendsto_of_tendsto
    (((I.normalized _ (cartier_add ca ce) hae).add
      (I.normalized _ (cartier_add ca cb) hab)).comp hlim)
    (((I.normalized _ (cartier_add (cartier_add ca cb) ce) habe).add
      (I.normalized _ ca ha)).comp hlim)
  refine Eventually.of_forall fun m => ?_
  obtain ⟨t,ht,ht',hs⟩ := h m ((m*r) • E).support
  have h₁ := grow hx hp ((m*r) • A) (smul_nonneg (Nat.zero_le (m*r)) he) ht ht' hs
  simp only [Function.comp_apply,smul_add,← add_div,← mul_add]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) (by positivity)) (by positivity)

lemma mixedComparison (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) (ha : AbsAmple A) (hb : AbsAmple B)
    (hab : AbsAmple (A+B)) (ca : Cartier A) (cb : Cartier B) (ce : Cartier E)
    (he : 0 ≤ E) : q I E A ≤ q I E (A+B) := by
  obtain ⟨g,hg,hg₀,hg'⟩ := expandTop I (realCartier ce) (realCartier ca)
  obtain ⟨u,hu,hu₀,hu'⟩ := expandTop I (realCartier ce) (realCartier (cartier_add ca cb))
  have hlim : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  suffices g 0 ≤ u 0 by
    rw [hg₀,hu₀] at this
    exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < (n+1:ℕ))).mp this
  apply le_of_tendsto_of_tendsto ((hg.tendsto _).comp hlim) ((hu.tendsto _).comp hlim)
  filter_upwards [eventually_gt_atTop 0,eventuallyShift hx ha (realCartier ce),
    eventuallyShift hx hab (realCartier ce)] with m hm h₁ h₂
  rw [smul_add] at h₂
  have ht := topComparison hx hp I (absNat ha hm) (absNat hb hm)
    (by simpa only [smul_add] using absNat hab hm) h₁ h₂ (cartierNat ca m) (cartierNat cb m) ce he
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have shift (D : Divisor X) : m • D + E = (m:ℝ) • (D + (m:ℝ)⁻¹ • E) := by
    rw [smul_add,smul_inv_smul₀ hm'.ne',Nat.cast_smul_eq_nsmul]
  rw [← smul_add,shift,shift,← Nat.cast_smul_eq_nsmul ℝ m (A+B),
    ← Nat.cast_smul_eq_nsmul ℝ m A,
    scaleTop I (realAdd (absReal ha) (realSmul (realCartier ce) _)),
    scaleTop I (absReal hab),
    scaleTop I (realAdd (absReal hab) (realSmul (realCartier ce) _)),
    scaleTop I (absReal ha),hg',hu',← mul_add,← mul_add] at ht
  have h := (mul_le_mul_iff_right₀ (pow_pos hm' (n+1))).mp ht
  change g (m:ℝ)⁻¹ ≤ u (m:ℝ)⁻¹
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr hm')).mp
  linarith

end BCHM.NV.Increment
end

/-! Pass the comparison of mixed degrees from rational polarizations to
arbitrary real polarizations, varying one coefficient at a time. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {n : ℕ}
    {π : X.S ⟶ U.S} {A B E : Divisor X}

private lemma allPositive {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ)
    (hc : ∀ i, 0 < c i) (F : (ι → ℝ) → ℝ) (x : ℝ)
    (hF : ∀ z i, Continuous fun t => F (Function.update z i t))
    (h : ∀ z : ι → ℝ, (∀ i, 0 < z i) → (∀ i, ∃ q : ℚ, z i = q) → x ≤ F z) :
    x ≤ F c := by
  suffices H : ∀ s : Finset ι, ∀ z : ι → ℝ, (∀ i, 0 < z i) →
      (∀ i, i ∉ s → ∃ q : ℚ, z i = q) → x ≤ F z from H Finset.univ c hc (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun z hz hr => h z hz fun i => hr i (Finset.notMem_empty i)
  | @insert i s hi ih =>
    intro z hz hr
    by_contra! hn
    have hm : ∀ᶠ t in 𝓝 (z i), 0 < t ∧ F (Function.update z i t) < x :=
      (lt_mem_nhds (hz i) : ∀ᶠ t in 𝓝 (z i), 0 < t).and
        ((hF z i).continuousAt.eventually (gt_mem_nhds (by simpa using hn)))
    obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
    obtain ⟨p,hp,hp'⟩ := exists_rat_btwn (ha.trans hb)
    obtain ⟨ht,ht'⟩ := hs ⟨hp,hp'⟩
    apply ht'.not_ge
    apply ih
    · intro j
      by_cases he : j = i
      · simpa [he] using ht
      simpa [Function.update_of_ne he] using hz j
    intro j hj
    by_cases he : j = i
    · exact ⟨p,by simp [he]⟩
    rw [Function.update_of_ne he]
    exact hr j (by simp [he,hj])

lemma compareIntegral (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) (hπ : ProjectiveOver π) (hi : IsIso U.toSpec)
    (ha : Ample π A) (hb : Ample π B) (ca : Cartier A) (ce : Cartier E)
    (he : 0 ≤ E) : q I E A ≤ q I E (A+B) := by
  obtain ⟨r,c,V,hv,rfl⟩ := hb
  let F (z : Fin (r+1) → ℝ) := q I E (A+∑ i, z i • V i)
  have hV (i) := realCartier (hv i).2.1
  apply allPositive c (fun i => (hv i).1) F
  · intro z i
    let S := (Finset.univ : Finset (Fin (r+1))).erase i
    let L := A + ∑ j ∈ S, z j • V j
    have hl : RCartier L :=
      realAdd (realCartier ca) (realSum _ _ (fun j => realSmul (hV j) _))
    have h : (fun t => F (Function.update z i t)) = fun t => q I E (L+t • V i) := by
      funext t
      unfold F L
      rw [add_assoc,← Finset.sum_erase_add _ _ (Finset.mem_univ i),Function.update_self]
      have hh : ∑ j ∈ S, Function.update z i t j • V j = ∑ j ∈ S, z j • V j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [show Finset.univ.erase i = S from rfl,hh]
    exact (congrArg Continuous h).mpr (qContinuous I hl (hV i) (realCartier ce))
  intro z hz hr
  let G := ∑ i, z i • V i
  have hg : Ample π G := ⟨r,z,V,fun i => ⟨hz i,(hv i).2⟩,rfl⟩
  have hrat : RationalDiv G := by
    intro P
    choose b hb using hr
    choose m hm using fun i => coeff_integer (hv i).2.1 P
    refine ⟨∑ i, b i * m i,?_⟩
    simp [G,Finsupp.finsetSum_apply,hb,hm]
  obtain ⟨m,hm,hc⟩ := Session5.ampleMultiple hrat hg
  have hab := addPositive hπ hx ha hg
  have h := mixedComparison hx hp I (absNat ⟨U,π,hi,hπ,ha⟩ hm)
    (absNat ⟨U,π,hi,hπ,hg⟩ hm)
    (by simpa only [smul_add] using absNat (A := A+G) ⟨U,π,hi,hπ,hab⟩ hm)
    (cartierNat ca m) hc.1 ce he
  rw [← smul_add,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,
    qScale I (realCartier ce) (realCartier ca),
    qScale I (realCartier ce) (ampleReal hab)] at h
  exact (mul_le_mul_iff_right₀ (pow_pos (show 0 < (m : ℝ) by exact_mod_cast hm) _)).mp h

end BCHM.NV.Increment
end

/-! Extend the mixed comparison from integral to real effective divisors
using rational approximation inside the original support. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {n : ℕ}
    {π : X.S ⟶ U.S} {A B E : Divisor X}

lemma linearFirst (I : IntersectionForm X (n+1)) (ha : RCartier A)
    {r : ℕ} (V : Fin r → Divisor X) (hv : ∀ i, Cartier (V i)) :
    ∃ L : (Fin r → ℝ) →ₗ[ℝ] ℝ, ∀ z, L z = q I (∑ i, z i • V i) A := by
  let f (z : Fin r → ℝ) := ∑ i, z i • V i
  have hf (z) : RCartier (f z) := realSum _ _ fun i => realSmul (realCartier (hv i)) _
  have h0 : q I 0 A = 0 := by simpa using (qLinear I realZero realZero ha 1).symm
  refine ⟨{ toFun := fun z => q I (f z) A
            map_add' := ?_
            map_smul' := ?_ },fun z => rfl⟩
  · intro x y
    have h : f (x+y) = f x + f y :=
      by simp only [f,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    rw [h]
    simpa only [one_smul,one_mul] using qLinear I (hf x) (hf y) ha 1
  intro t x
  have h : f (t • x) = t • f x := by simp only [f,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
  rw [h]
  simpa [h0] using qLinear I realZero (hf x) ha t

private lemma ratCartier {r : ℕ} (V : Fin r → Divisor X) (hv : ∀ i, Cartier (V i))
    (z : Fin r → ℝ) (hz : ∀ i, ∃ q : ℚ, z i = q) : QCartier (∑ i, z i • V i) := by
  let F := ∑ i, z i • V i
  have hrat : RationalDiv F := by
    intro P
    choose b hb using hz
    choose m hm using fun i => coeff_integer (hv i) P
    refine ⟨∑ i, b i * m i,?_⟩
    simp [F,Finsupp.finsetSum_apply,hb,hm]
  let S := insert 1 (Finset.univ.image z)
  obtain ⟨φ,hp,hi⟩ := Session5.integerWeights {1} S (by simp)
  obtain ⟨m,hm,hφ⟩ := Session5.positiveIndex φ (hp _ (Finset.mem_singleton_self _))
    (hi _ (Finset.mem_insert_self ..))
  refine ⟨m,hm,?_⟩
  change Cartier (m • F)
  rw [← Session5.mappedRational φ hrat hφ]
  unfold F
  rw [map_sum]
  refine Comparison.cartierSum _ _ (fun i => ?_)
  obtain ⟨a,ha⟩ := hi _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem z (Finset.mem_univ i)))
  rw [Session5.mappedCartier φ (hv i) ha]
  exact Comparison.cartierInt (hv i) a

lemma compareEffective (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) (hπ : ProjectiveOver π) (hi : IsIso U.toSpec)
    (ha : Ample π A) (hb : Ample π B) (ca : Cartier A) (ce : RCartier E)
    (he : 0 ≤ E) : q I E A ≤ q I E (A+B) := by
  obtain ⟨r,c,V,hv,hE⟩ := ce
  have hab := ampleReal (addPositive hπ hx ha hb)
  obtain ⟨L,hL⟩ := linearFirst I (realCartier ca) V hv
  obtain ⟨R,hR⟩ := linearFirst I hab V hv
  let S := {z : Fin r → ℝ | L z ≤ R z}
  have hS : Convex ℝ S := by
    intro x hx' y hy a b ha' hb' _
    change L (a • x + b • y) ≤ R (a • x + b • y)
    simp only [map_add,map_smul,smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx' ha') (mul_le_mul_of_nonneg_left hy hb')
  rw [hE,← hL,← hR]
  apply (convexHull_min (Set.Subset.refl S) hS)
  apply Session5.rationalHull c (E.support.image E)
  intro f hf hpos hrat
  let z := fun i => f (c i)
  let F := ∑ i, z i • V i
  have hn : 0 ≤ F := by
    intro P
    have h : 0 ≤ f (E P) := by
      rcases (show 0 ≤ E P from he P).eq_or_lt with hp'|hp'
      · simp [← hp']
      exact (hpos _ (Finset.mem_image_of_mem E (Finsupp.mem_support_iff.mpr hp'.ne')) hp').le
    simp only [F,hE,Finsupp.zero_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
      map_sum] at h ⊢
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    obtain ⟨a,ha'⟩ := coeff_integer (hv i) P
    rw [ha',mul_comm,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,mul_comm]
  obtain ⟨m,hm,hm'⟩ := ratCartier V hv z hrat
  have h := compareIntegral hx hp I hπ hi ha hb ca hm' (smul_nonneg (Nat.zero_le m) hn)
  have hc : RCartier F := realSum _ _ fun i => realSmul (realCartier (hv i)) _
  have hs {D : Divisor X} (hd : RCartier D) :
      q I (m • F) D = (m : ℝ) * q I F D := by
    have h0 : q I 0 D = 0 := by simpa using (qLinear I realZero realZero hd 1).symm
    simpa [h0,Nat.cast_smul_eq_nsmul] using qLinear I realZero hc hd m
  change L z ≤ R z
  rw [hL,hR]
  rw [hs (realCartier ca),hs hab] at h
  exact (mul_le_mul_iff_right₀ (show 0 < (m:ℝ) by exact_mod_cast hm)).mp h

end BCHM.NV.Increment
end

/-! Passage to the closure of the big cone. A zero mixed degree then
vanishes for an integral ample polarization too, so the numerical index
theorem applies after a first variation. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {n : ℕ}
    {π : X.S ⟶ U.S} {A B D E H : Divisor X}

private lemma compareBig (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) (hπ : ProjectiveOver π) (hi : IsIso U.toSpec)
    (ha : Ample π A) (hb : Ample π B) (ca : Cartier A)
    (ce : RCartier E) (he : AbsBig E) : q I E A ≤ q I E (A+B) := by
  obtain ⟨Z,hz,hze⟩ := he
  have hh := addPositive hπ hx ha hb
  have h₁ := monoNef hx hp I (absNef hx ⟨U,π,hi,hπ,ha⟩) (absNef hx ⟨U,π,hi,hπ,hb⟩)
    (absNef hx ⟨U,π,hi,hπ,hh⟩) (absNef hx hz)
  have hd := realSub ce (absReal hz)
  have h₂ := compareEffective hx hp I hπ hi ha hb ca hd (sub_nonneg.mpr hze)
  have h₃ := qLinear I hd (absReal hz) (ampleReal ha) 1
  have h₄ := qLinear I hd (absReal hz) (ampleReal hh) 1
  rw [one_smul,one_mul,sub_add_cancel] at h₃ h₄
  rw [h₃,h₄]
  exact add_le_add h₂ h₁

variable (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) (hc : RCartier D) (hh : AbsAmple H)
    (hd : ∀ ε : ℝ, 0 < ε → AbsBig (D+ε • H))
include hx hp hc hh hd

lemma compareLimit (hπ : ProjectiveOver π) (hi : IsIso U.toSpec)
    (ha : Ample π A) (hb : Ample π B) (ca : Cartier A) :
    q I D A ≤ q I D (A+B) := by
  have hlim (M : Divisor X) : Tendsto (fun t : ℝ => q I D M + t * q I H M)
      (𝓝[>] 0) (𝓝 (q I D M)) := by
    have hu : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := q I D M)).add (hu.mul_const (q I H M))
  apply le_of_tendsto_of_tendsto (hlim A) (hlim (A+B))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← qLinear I hc (absReal hh) (ampleReal ha),
    ← qLinear I hc (absReal hh) (ampleReal (addPositive hπ hx ha hb))]
  exact compareBig hx hp I hπ hi ha hb ca (realAdd hc (realSmul (absReal hh) ε)) (hd ε hε)

lemma lowerIntegral (ha : AbsAmple A) (ca : Cartier A) : 0 ≤ q I D A := by
  obtain ⟨U,f,hi,hf,h⟩ := ha
  have h' := compareLimit hx hp I hc hh hd hf hi h h ca
  rw [← two_smul ℝ A,qScale I hc (realCartier ca)] at h'
  have hpow : (1:ℝ) < 2^(n+1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
  exact nonneg_of_mul_nonneg_right
    (show 0 ≤ (2^(n+1)-1) * q I D A by rw [sub_mul,one_mul]; exact sub_nonneg.mpr h')
    (sub_pos.mpr hpow)

lemma lowerAmple (ha : AbsAmple A) :
    ∃ B : Divisor X, Cartier B ∧ AbsAmple B ∧
      ∃ m : ℕ, 0 < m ∧ q I D B ≤ (m:ℝ)^(n+1) * q I D A := by
  have ha' := absReal ha
  obtain ⟨U,f,hi,hf,h⟩ := ha
  obtain ⟨B,hB,_⟩ := effectiveAmple hx hf
  have cb := hB.1
  have hb'' := ampleOfCartier hB
  obtain ⟨ε,hε,hopen⟩ := ampleOpen f hf hx A B h (realCartier cb)
  have hlim : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨m,hm,h₁⟩ := ((eventually_gt_atTop 0).and (hlim.eventually (gt_mem_nhds hε))).exists
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₂ := scalePositive (hopen (-(m:ℝ)⁻¹) (by rw [abs_neg,abs_of_pos (inv_pos.mpr hm')]; simpa using h₁)) hm'
  rw [smul_add,neg_smul,smul_neg,smul_inv_smul₀ hm'.ne'] at h₂
  have h₃ := compareLimit hx hp I hc hh hd hf hi hb'' h₂ cb
  rw [show B + ((m:ℝ) • A + -B) = (m:ℝ) • A by abel,qScale I hc ha'] at h₃
  exact ⟨B,cb,⟨U,f,hi,hf,hb''⟩,m,hm,h₃⟩

lemma lower (ha : AbsAmple A) : 0 ≤ q I D A := by
  obtain ⟨B,cb,hb,m,hm,hle⟩ := lowerAmple hx hp I hc hh hd ha
  exact nonneg_of_mul_nonneg_right ((lowerIntegral hx hp I hc hh hd hb cb).trans hle)
    (pow_pos (show (0:ℝ) < m by exact_mod_cast hm) _)

lemma zeroIndex (he : q I D H = 0) : AbsTrivial D := by
  obtain ⟨A,ca,ha,m,_,hle⟩ := lowerAmple hx hp I hc hh hd hh
  rw [he,mul_zero] at hle
  have hz := le_antisymm hle (lowerIntegral hx hp I hc hh hd ha ca)
  have hI : I.pair A A D = 0 := (I.pair_comm A A D).trans (by
    unfold q at hz
    have hh' : (Fin.cons A (fun _ : Fin n => A)) = fun _ => A := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp
    rwa [IntersectionForm.pair,hh'])
  obtain ⟨hneg,hiff⟩ := numericalIndex hx hp I A D ha ca hc hI
  apply hiff.mp
  apply le_antisymm hneg
  obtain ⟨g,hg,hg₀,hg'⟩ := expandQ I hc (realCartier ca) hc
  suffices 0 ≤ g 0 by
    rw [hg₀] at this
    exact nonneg_of_mul_nonneg_right this (by positivity)
  obtain ⟨U,f,hi,hf,h⟩ := ha
  obtain ⟨ε,hε,hopen⟩ := ampleOpen f hf hx A D h hc
  apply ge_of_tendsto ((hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with t ht ht'
  change 0 < t at ht
  have h₁ := lower hx hp I hc hh hd (A := A+t • D) ⟨U,f,hi,hf,hopen t (by rwa [abs_of_pos ht])⟩
  rw [hg',hz,zero_add] at h₁
  exact nonneg_of_mul_nonneg_right h₁ ht

omit hx hp hc hh hd in
private lemma genericImage (h : topologicalKrullDim X.S = 1) (C : Curve X) :
    C.f (genericPoint C.T.S) = genericPoint X.S := by
  let x := C.f (genericPoint C.T.S)
  by_contra hn
  have hlt : x < genericPoint X.S :=
    ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes x),fun hg =>
      hn ((Scheme.le_iff_specializes.mp hg).antisymm (genericPoint_specializes x)).eq⟩
  have hall (z : C.T.S) : C.f z = x := by
    have hle : C.f z ≤ x := Scheme.le_iff_specializes.mpr
      ((genericPoint_specializes z).map C.f.continuous)
    by_contra hne
    have hu : (Order.coheight (C.f z) : WithBot ℕ∞) ≤ 1 := by
      rw [← h, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
      exact Order.coheight_le_krullDim _
    have hl' : C.f z < x := ⟨hle,fun h' => hne ((Scheme.le_iff_specializes.mp h').antisymm (Scheme.le_iff_specializes.mp hle)).eq⟩
    have hl := (Order.coheight_add_one_le hl').trans
      (show Order.coheight (C.f z) ≤ 1 by exact_mod_cast hu)
    have hh : (1:ℕ∞) ≤ Order.coheight x :=
      le_trans (by simp) (Order.coheight_add_one_le hlt)
    have hh' := (add_le_add_left hh (1:ℕ∞)).trans hl
    norm_num at hh'
  obtain ⟨u,v,hv⟩ := C.nonconstant
  exact hv ((hall u).trans (hall v).symm)

omit hp in
lemma curveNef (h : topologicalKrullDim X.S = 1) : AbsNef D := by
  refine ⟨hc,fun C => ?_⟩
  have hlim : Continuous (fun t : ℝ => degree C D + t * degree C H) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have ht : Tendsto (fun t : ℝ => degree C D + t * degree C H) (𝓝[>] 0) (𝓝 (degree C D)) :=
    by simpa using (hlim.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨A,ha,hle⟩ := hd t ht
  obtain ⟨V,⟨v,hv⟩,hV⟩ := degreeComparisonOpen hx (absReal ha)
    (realAdd hc (realSmul (absReal hh) t)) hle
  rw [← linearDegree hx C D H t hc (absReal hh)]
  refine ((absNef hx ha).2 C).trans (hV C ?_)
  rw [genericImage h C]
  exact (genericPoint_specializes v).mem_open V.isOpen hv

end BCHM.NV.Increment
end
