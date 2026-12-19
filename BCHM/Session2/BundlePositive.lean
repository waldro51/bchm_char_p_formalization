module

import BCHM.Session2.RestrictedOrders
import BCHM.Session1.SystemsTwists
public import BCHM.Session2.BundleChart
import BCHM.Session2.Joint
import BCHM.Session2.SourceWeight
import BCHM.Session5.AmpleSums
import BCHM.Session1.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Nonvanishing loci in the two bundle charts. The zero and infinity
sections are disjoint, and the divisor of the coordinate exchanges their
canonical generators after twisting by the weight of the bundle. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Bundle
open Frobenius Lattice
variable {k : Type u} [Field k] {S W : Variety k} {N M L : Divisor S} (R : Bundle N)
    {M' L' : Divisor R.T} {a : S.F} {y : R.T.S} {m : ℕ}

theorem pullLocal (hs : IsNormal S.S) (h : Restriction R.π M M') (ha : Local M (R.π y) a) :
    Local M' y (R.ι a) := by
  by_cases h0 : R.ι a = 0
  · exact .inl h0
  refine .inr fun E hE => restrictionOrder hs R.π E _ h0 ?_ (R.pull a) h
  exact ha.imp_right fun hh F hF => hh F (hF.trans (hE.map R.π.continuous))

theorem inverseReg (ha : Reg (R.π y) a) (hb : Reg y (R.ι a)⁻¹) (h0 : a ≠ 0) :
    Reg (R.π y) a⁻¹ := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have he := Session1.restrict_germ R.π y u
  rw [hu] at he
  have hunit : IsUnit (R.π.stalkMap y u) := by
    refine IsUnit.of_mul_eq_one v ?_
    apply IsFractionRing.injective (R.T.S.presheaf.stalk y) R.T.S.functionField
    rw [map_mul,restrictUnique he (R.pull a),hv,map_one,mul_inv_cancel₀ ((map_ne_zero R.ι).mpr h0)]
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp ((isUnit_map_iff (R.π.stalkMap y).hom u).mp hunit)
  refine ⟨w,(inv_eq_of_mul_eq_one_right ?_).symm⟩
  rw [← hu,← map_mul,hw,map_one]

theorem generator_iff {X : Variety k} {B : Divisor X} {s : X.F} {x : X.S}
    (hs : s ≠ 0) (h : Local (m • B) x s) :
    GeneratesAt B m s x ↔ Local (-(m • B)) x s⁻¹ := by
  constructor
  · rintro ⟨_,V,hv,he⟩
    refine .inr fun P hp => ?_
    have hz := he P (hp.mem_open V.isOpen hv)
    simp only [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul] at hz ⊢
    linarith
  · intro hinv
    obtain ⟨U,hu,h₁⟩ := onNear h
    obtain ⟨V,hv,h₂⟩ := onNear hinv
    refine ⟨hs,U ⊓ V,⟨hu,hv⟩,fun P hp => ?_⟩
    have h₃ := (h₁ _ hp.1).resolve_left hs P (specializes_refl _)
    have h₄ := (h₂ _ hp.2).resolve_left (inv_ne_zero hs) P (specializes_refl _)
    simp only [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul]
      at h₃ h₄ ⊢
    linarith

theorem pullGenerator (hs : IsNormal S.S) (h : Restriction R.π M M') (hc : Cartier M)
    (h0 : a ≠ 0) (ha : Local (m • M) (R.π y) a) :
    GeneratesAt M' m (R.ι a) y ↔ GeneratesAt M m a (R.π y) := by
  have hpos := restrictionNat h m
  have hneg : Restriction R.π (-(m • M)) (-(m • M')) := by
    simpa using restrictionSub (restrictionNat h 0) hpos
  rw [generator_iff ((map_ne_zero R.ι).mpr h0) (R.pullLocal hs hpos ha),generator_iff h0 ha]
  refine ⟨fun hinv => ?_,fun hinv => by simpa using R.pullLocal hs hneg hinv⟩
  obtain ⟨t,ht⟩ := eqnAt (cartierNat hc m) (R.π y)
  have hu := (localEqn hs ht).mp ha
  have hv := R.pullLocal hs hpos (invertLocal ht)
  have hi : Reg y (R.ι (t*a))⁻¹ := regOfLocal R.normal (by
    simpa only [map_mul,map_inv₀,mul_inv,add_neg_cancel] using localMul hv hinv)
  have hr := R.inverseReg hu hi (mul_ne_zero (eqn_ne ht) h0)
  have ht' : Local (-(m • M)) (R.π y) t := by
    obtain ⟨V,hv,_,he⟩ := ht
    exact .inr fun P hp => by
      rw [Finsupp.neg_apply,he P (hp.mem_open V.isOpen hv), add_neg_cancel]
  simpa only [add_zero,mul_inv,mul_inv_cancel_left₀ (eqn_ne ht)] using localMul ht' (localOfReg hr)

theorem axis {X : Variety k} {A : Prime X} {B : Divisor X} {s : X.F} {x : X.S}
    {d : ℕ} (hd : 0 < d) (hm : 0 < m) (hs : s ≠ 0) (h : Local (m • B) x s) :
    GeneratesAt (d • A.divisor + B) m s x ↔ x ∉ A.locus ∧ GeneratesAt B m s x := by
  have eq (Q : Prime X) (hQ : A ≠ Q) : (d • A.divisor+B) Q = B Q := by
    simp [Prime.divisor,hQ]
  constructor
  · rintro ⟨_,V,hv,he⟩
    have hV (P : Prime X) (hp : P.val ∈ V) (hp' : P.val ⤳ x) : A ≠ P := by
      rintro rfl
      have h₀ := h.resolve_left hs A hp'
      have hh := he A hp
      simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Prime.divisor,
        Finsupp.single_eq_same,mul_one] at h₀ hh
      have hpos : (0 : ℝ) < (m:ℝ)*d := by positivity
      linarith
    have hx : x ∉ A.locus := fun ha => hV A
      ((specializes_iff_mem_closure.mpr ha).mem_open V.isOpen hv)
      (specializes_iff_mem_closure.mpr ha) rfl
    let U : X.S.Opens := ⟨A.locusᶜ,isClosed_closure.isOpen_compl⟩
    refine ⟨hx,hs,V ⊓ U,⟨hv,hx⟩,fun Q hQ => ?_⟩
    have hne : A ≠ Q := fun h => hQ.2 (subset_closure (Set.mem_singleton_iff.mpr
      (congrArg Subtype.val h.symm)))
    simpa only [eq Q hne] using he Q hQ.1
  · rintro ⟨hx,_,V,hv,he⟩
    let U : X.S.Opens := ⟨A.locusᶜ,isClosed_closure.isOpen_compl⟩
    refine ⟨hs,V ⊓ U,⟨hv,hx⟩,fun Q hQ => ?_⟩
    rw [eq Q (fun h => hQ.2 (subset_closure (Set.mem_singleton_iff.mpr (congrArg Subtype.val h.symm))))]
    exact he Q hQ.1

variable {A : Prime R.T} {B : Divisor R.T} {u : R.T.F} {d : ℕ}
    {π : S.S ⟶ W.S}

theorem coordinate (hs : IsNormal S.S) (h : Restriction R.π M M') (hc : Cartier M)
    (hd : 0 < d) (hu : Principal (d • A.divisor + M' - B) u) (hm : 0 < m)
    (h0 : a ≠ 0) (ha : Local (m • M) (R.π y) a) :
    Local (m • B) y (R.ι a*u^m) ∧ (GeneratesAt B m (R.ι a*u^m) y ↔
      y ∉ A.locus ∧ GeneratesAt M m a (R.π y)) := by
  have hv := R.pullLocal hs (restrictionNat h m) ha
  have he : Local (m • (d • A.divisor+M')) y (R.ι a) := by
    rw [smul_add]
    exact localMono (le_add_of_nonneg_left
      (nsmul_nonneg (nsmul_nonneg (primeEffective _) _) _)) hv
  have hp := principalPow hu m
  rw [smul_sub] at hp
  have hne := (map_ne_zero R.ι).mpr h0
  have heq (P : Prime R.T) : (ord P (R.ι a*u^m) : ℝ) + m*B P =
      ord P (R.ι a) + m*(d • A.divisor+M') P := by
    have ho := hp.2 P
    rw [Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,nsmul_eq_mul,nsmul_eq_mul] at ho
    rw [ord,Scheme.ord_mul hne (pow_ne_zero m hu.1),Int.cast_add]
    unfold ord at ho ⊢
    linarith
  refine ⟨principalTransfer hp he,?_⟩
  rw [← R.pullGenerator hs h hc h0 ha,← axis hd hm hne hv]
  constructor
  · rintro ⟨_,U,hU,h'⟩
    exact ⟨hne,U,hU,fun P hP => (heq P).symm.trans (h' P hP)⟩
  · rintro ⟨_,U,hU,h'⟩
    exact ⟨mul_ne_zero hne (pow_ne_zero _ hu.1),U,hU,fun P hP => (heq P).trans (h' P hP)⟩

theorem chartAmple (hs : IsNormal S.S) (h : Restriction R.π M M') (hc : AmpleCartier π M)
    (hd : 0 < d) (hu : Principal (d • A.divisor + M' - B) u)
    (U : R.T.S.Opens) (hU : A.locus = (U : Set R.T.S)ᶜ)
    (hA : ∀ V : S.S.affineOpens, Nonempty V.val → IsAffineOpen (U ⊓ R.π ⁻¹ᵁ V.val))
    (V : W.S.affineOpens) (x : R.T.S) (hx : (R.π ≫ π) x ∈ V.val) (ho : x ∈ U) :
    ∃ (m : ℕ) (f : R.T.F) (O : R.T.S.Opens), 0 < m ∧
      IsSection B ((R.π ≫ π) ⁻¹ᵁ V.val) m f ∧ x ∈ O ∧ IsAffineOpen O ∧
      ∀ y, y ∈ O ↔ (R.π ≫ π) y ∈ V.val ∧ GeneratesAt B m f y := by
  obtain ⟨m,a,L,hm,ha,hxL,hL,he⟩ := hc.2 V (R.π x) hx
  have ha0 := ((he _).mp hxL).2.1
  refine ⟨m,R.ι a*u^m,U ⊓ R.π ⁻¹ᵁ L,hm,sectionOn.mpr (fun y hy =>
    (R.coordinate hs h hc.1 hd hu hm ha0 (sectionOn.mp ha (R.π y) hy)).1),⟨ho,hxL⟩,
    hA ⟨L,hL⟩ ⟨⟨_,hxL⟩⟩,fun y => ?_⟩
  change y ∈ U ∧ R.π y ∈ L ↔ π (R.π y) ∈ V.val ∧ _
  rw [he]
  by_cases hy : π (R.π y) ∈ V.val
  · rw [(R.coordinate hs h hc.1 hd hu hm ha0 (sectionOn.mp ha (R.π y) hy)).2,hU]
    simp [hy]
  · simp [hy]

theorem axisCartier {N' : Divisor R.T} (h : Principal
    (R.Z₀.divisor-R.Zᵢ.divisor+N') R.ζ) (hc : Cartier (d • N')) :
    Cartier (d • R.Zᵢ.divisor) := by
  intro y
  have hy : y ∈ R.U₀ ⊔ R.Uᵢ := by rw [R.cover]; exact trivial
  rcases hy with hy|hy
  · refine ⟨R.U₀,1,hy,one_ne_zero,fun P hp => ?_⟩
    have hn : R.Zᵢ ≠ P := by
      rintro rfl
      have hz : R.Zᵢ.val ∈ R.Zᵢ.locus := subset_closure rfl
      rw [R.axes.2] at hz
      exact hz hp
    simp [ord,Prime.divisor,hn]
  obtain ⟨V,t,hv,ht,he⟩ := hc y
  refine ⟨R.Uᵢ ⊓ V,t/R.ζ^d,⟨hy,hv⟩,div_ne_zero ht (pow_ne_zero _ h.1),fun P hp => ?_⟩
  have hn : R.Z₀ ≠ P := by
    rintro rfl
    have hz : R.Z₀.val ∈ R.Z₀.locus := subset_closure rfl
    rw [R.axes.1] at hz
    exact hz hp.1
  have hh := (principalPow h d).2 P
  rw [smul_add,smul_sub,Finsupp.add_apply,Finsupp.sub_apply,he P hp.2,
    show (d • R.Z₀.divisor) P = 0 by simp [Prime.divisor,hn]] at hh
  rw [ord,Scheme.ord_div _ ht (pow_ne_zero _ h.1),Int.cast_sub]
  unfold ord at hh
  linarith

theorem sumRest (h : Restriction R.π M M') (g : Restriction R.π L L') :
    Restriction R.π (M+L) (M'+L') := by
  have h' : Restriction R.π (-L) (-L') := by
    simpa using restrictionSub (restrictionNat g 0) g
  simpa only [sub_neg_eq_add] using restrictionSub h h'

theorem amplePair {N' : Divisor R.T} (hs : IsNormal S.S)
    (hn : Restriction R.π N N') (hz : Principal (R.Z₀.divisor-R.Zᵢ.divisor+N') R.ζ)
    (hd : 0 < d) (ha : AmpleCartier π (d • N)) (hc : Cartier (d • N'))
    (h : Restriction R.π M M') (ham : AmpleCartier π M) (hm : Cartier M') :
    AmpleCartier (R.π ≫ π) (d • R.Zᵢ.divisor + M') := by
  refine ⟨cartierAdd (R.axisCartier hz hc) hm,fun V y hy => ?_⟩
  have hb : y ∈ R.U₀ ⊔ R.Uᵢ := by rw [R.cover]; exact trivial
  rcases hb with hb|hb
  · exact R.chartAmple (u := 1) (A := R.Zᵢ) hs h ham hd (by rw [sub_self]; exact principalUnit) _ R.axes.2
      (fun W hw => (R.plus W hw).1) V y hy hb
  have hp : Principal (d • R.Z₀.divisor + (d • N'+M') - (d • R.Zᵢ.divisor+M'))
      (R.ζ^d) := by
    rw [show d • R.Z₀.divisor + (d • N'+M') - (d • R.Zᵢ.divisor+M') =
      d • (R.Z₀.divisor-R.Zᵢ.divisor+N') by rw [smul_add,smul_sub]; abel]
    exact principalPow hz d
  exact R.chartAmple hs (R.sumRest (restrictionNat hn d) h) (Session5.addAmpleCartier ha ham)
    hd hp _ R.axes.1 (fun W hw => (R.minus W hw).1) V y hy hb

theorem semi [IsAffine W.S] {N' : Divisor R.T} (hs : IsNormal S.S)
    (hn : Restriction R.π N N') (hz : Principal (R.Z₀.divisor-R.Zᵢ.divisor+N') R.ζ)
    (hd : 0 < d) (ha : AmpleCartier π (d • N)) (hc : Cartier (d • N')) :
    SemiampleQ (R.π ≫ π) R.Zᵢ.divisor := by
  obtain ⟨m,hm,hgen⟩ := finiteSpans (Session1.ampleOfCartier ha)
    (show QCartier (d • N) from ⟨1,one_pos,by simpa using ha.1⟩)
  obtain ⟨_,r,f,hf,hg⟩ := hgen m (dvd_refl _)
  let q := m*d
  have hq : 0 < q := Nat.mul_pos hm hd
  have hq' : Cartier (q • N') := by rw [show q = m*d from rfl,mul_smul]; exact cartierNat hc _
  have hqN : Cartier (q • N) := by rw [show q = m*d from rfl,mul_smul]; exact cartierNat ha.1 _
  refine ⟨q,hq,R.axisCartier hz hq',fun V y _ => ?_⟩
  have hb : y ∈ R.U₀ ⊔ R.Uᵢ := by rw [R.cover]; exact trivial
  rcases hb with hb|hb
  · refine ⟨1,sectionOn.mpr (fun x _ => ?_),one_ne_zero,R.U₀,hb,fun P hp => ?_⟩
    · rw [one_smul]
      exact localMono (nsmul_nonneg (primeEffective _) _) (.inr fun P _ => by simp [ord])
    have hn' : R.Zᵢ ≠ P := by
      rintro rfl
      have h₀ : R.Zᵢ.val ∈ R.Zᵢ.locus := subset_closure rfl
      rw [R.axes.2] at h₀
      exact h₀ hp
    simp [Prime.divisor,hn',ord]
  obtain ⟨i,hi⟩ := hg (R.π y)
  have hloc (x : S.S) : Local (1 • (q • N)) x (f i) := by
    rw [one_smul,show q = m*d from rfl,mul_smul]
    exact hf i x
  have hp : Principal (q • R.Z₀.divisor + q • N' - q • R.Zᵢ.divisor) (R.ζ^q) := by
    rw [show q • R.Z₀.divisor + q • N' - q • R.Zᵢ.divisor =
      q • (R.Z₀.divisor-R.Zᵢ.divisor+N') by rw [smul_add,smul_sub]; abel]
    exact principalPow hz q
  have hc' (x : R.T.S) := R.coordinate hs (restrictionNat hn q) hqN hq hp
    one_pos hi.1 (hloc (R.π x))
  refine ⟨_,sectionOn.mpr (fun x _ => (hc' x).1),(hc' y).2.mpr ⟨?_,?_⟩⟩
  · rw [R.axes.1]; exact fun h => h hb
  · rw [show q = m*d from rfl,mul_smul]
    simpa only [GeneratesAt,Nat.cast_one,one_mul,Finsupp.smul_apply,nsmul_eq_mul] using hi

theorem amplePerturb {N' : Divisor R.T} (hs : IsNormal S.S)
    (hn : Restriction R.π N N') (hz : Principal (R.Z₀.divisor-R.Zᵢ.divisor+N') R.ζ)
    (hd : 0 < d) (ha : AmpleCartier π (d • N)) (hc : Cartier (d • N'))
    (h : Restriction R.π M M') (ham : AmpleCartier π (d • M)) (hm : Cartier (d • M'))
    {ε : ℚ} (he : 0 < ε) :
    Ample (R.π ≫ π) (R.Zᵢ.divisor + (ε : ℝ) • M') := by
  let a := ε.num.natAbs
  let b := ε.den
  have ha' : 0 < a := Int.natAbs_pos.mpr (Rat.num_pos.mpr he).ne'
  have hb : 0 < b := ε.den_pos
  have heq : (a:ℚ)/b = ε := by
    unfold a b
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (Rat.num_pos.mpr he),Rat.num_div_den]
  have ha₁ := Session5.natAmpleCartier ha hb
  have ha₂ := Session5.natAmpleCartier ham ha'
  have hc₁ := cartierNat hc b
  have hc₂ := cartierNat hm a
  rw [← mul_smul] at ha₁ ha₂ hc₁ hc₂
  have hg := R.amplePair hs hn hz (Nat.mul_pos hb hd) ha₁ hc₁ (restrictionNat h (a*d)) ha₂ hc₂
  refine ⟨0,fun _ => (((b*d:ℕ):ℝ))⁻¹,fun _ => (b*d) • R.Zᵢ.divisor + (a*d) • M',
    fun _ => ⟨by positivity,hg⟩,?_⟩
  rw [Fin.sum_univ_one]
  have hr : (ε:ℝ) = (a:ℝ)/b := by simpa using congrArg (fun c : ℚ => (c:ℝ)) heq.symm
  rw [hr,smul_add,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]
  congr 2
  push_cast
  field_simp

/-- Multiplication by the principal correction preserves every affine generating open. -/
theorem changeFrame (ha : AmpleCartier π M) (h : Principal (M-L) a) :
    AmpleCartier π L := by
  have hc : Cartier (M-L) := fun _ => ⟨⊤,_,trivial,h.1,fun P _ => h.2 P⟩
  have hL := cartierAdd ha.1 (Session1.cartier_neg hc)
  rw [← sub_eq_add_neg,sub_sub_cancel] at hL
  refine ⟨hL,fun V x hx => ?_⟩
  obtain ⟨m,b,U,hm,hb,hxU,ha',hg⟩ := ha.2 V x hx
  have hb0 := ((hg _).mp hxU).2.1
  have he (P : Prime S) : (ord P (b * a^m) : ℝ) + m * L P = ord P b + m * M P := by
    have hh := h.2 P
    rw [Finsupp.sub_apply] at hh
    simp only [ord,Scheme.ord_mul hb0 (pow_ne_zero m h.1),Scheme.ord_pow,
      Int.cast_add,Int.cast_mul,Int.cast_natCast] at hh ⊢
    rw [← hh]; ring
  have hp := principalPow h m
  rw [smul_sub] at hp
  refine ⟨m,b*a^m,U,hm,sectionOn.mpr (fun y hy => principalTransfer hp
    (sectionOn.mp hb y hy)),hxU,ha',fun y => ?_⟩
  rw [hg]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,W,hW,hw⟩
    exact ⟨mul_ne_zero hb0 (pow_ne_zero m h.1),W,hW,fun P hp => (he P).trans (hw P hp)⟩
  · rintro ⟨_,W,hW,hw⟩
    exact ⟨hb0,W,hW,fun P hp => (he P).symm.trans (hw P hp)⟩

variable {X : Variety k} {D : TwoFloors X W} {C : Crossing D}

theorem cutWeight (G : Cut C) (hg : G.Valid) (v : Ray) (hv : 0 < slope D.ρ v) :
    ∃ d : ℕ, 0 < d ∧ AmpleCartier G.π (d • (v.2 • G.H - v.1 • G.Q)) := by
  obtain ⟨n,hn,ha⟩ := Session5.ampleMultiple (Bounded.rationalOfQCartier hg.2.1) hg.2.2.1
  let l : ℤ := C.h * (v.2:ℤ) + C.l * v.1
  have hl : 0 < l := by
    have hh : (0:ℚ) < C.h := by exact_mod_cast C.positive
    have ht := mul_pos hh hv
    rw [slope,C.slope] at ht
    have he : (l:ℚ) = (C.h:ℚ) * ((v.2:ℚ) + (C.l:ℚ)/C.h * v.1) := by
      unfold l; push_cast; field_simp
    exact_mod_cast (show (0:ℚ) < l by rw [he]; exact ht)
  have hle : (l.toNat:ℤ) = l := Int.toNat_of_nonneg hl.le
  have eq : l.toNat • G.H - C.h • (v.2 • G.H - v.1 • G.Q) =
      v.1 • (C.h • G.Q + C.l • G.H) := by
    rw [← natCast_zsmul,hle]
    unfold l
    rw [add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,natCast_zsmul,smul_sub,
      smul_add,smul_comm C.l v.1,smul_comm C.h v.1]
    abel
  have hp := principalPow hg.2.2.2.2.2.1 v.1
  rw [← eq] at hp
  have hp' := principalPow hp n
  rw [smul_sub,smul_comm n l.toNat,← mul_smul n C.h] at hp'
  exact ⟨n*C.h,Nat.mul_pos hn C.positive,
    changeFrame (Session5.natAmpleCartier ha (show 0 < l.toNat by omega)) hp'⟩

theorem positive [IsAffine W.S] (hs : IsNormal S.S) (ha : Ample π M) (hq : QCartier M)
    (h : Restriction R.π M M') (hn : ∃ d : ℕ, 0 < d ∧ AmpleCartier π (d • N)) :
    SemiampleQ (R.π ≫ π) R.Zᵢ.divisor ∧
    ∀ ε : ℚ, 0 < ε → Ample (R.π ≫ π) (R.Zᵢ.divisor + (ε : ℝ) • M') := by
  obtain ⟨n,hn,hN⟩ := hn
  obtain ⟨m,hm,hM⟩ := Session5.ampleMultiple (Bounded.rationalOfQCartier hq) ha
  obtain ⟨N',hr,hz⟩ := R.divisor
  obtain ⟨a,ha,_,hc,_⟩ := id hr
  obtain ⟨b,hb,_,hc',_⟩ := id h
  let d := m*n*a*b
  have hd : 0 < d := by unfold d; positivity
  have h₁ : AmpleCartier π (d • N) := by
    rw [show d = m*a*b*n by unfold d; ring,mul_smul]
    exact Session5.natAmpleCartier hN (by positivity)
  have h₂ : AmpleCartier π (d • M) := by
    rw [show d = n*a*b*m by unfold d; ring,mul_smul]
    exact Session5.natAmpleCartier hM (by positivity)
  have h₃ : Cartier (d • N') := by
    rw [show d = m*n*b*a by unfold d; ring,mul_smul]
    exact cartierNat hc _
  have h₄ : Cartier (d • M') := by
    unfold d; rw [mul_smul]; exact cartierNat hc' _
  exact ⟨R.semi hs hr hz hd h₁ h₃,fun _ he => R.amplePerturb hs hr hz hd h₁ h₃ h h₂ h₄ he⟩

end BCHM.Comparison.Bundle
end
