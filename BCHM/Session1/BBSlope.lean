module

public import BCHM.Intersection
public import BCHM.Session1.BBApproximate
public import BCHM.Session1.BBRegularFrame
public import BCHM.Session1.BBRestriction
public import BCHM.Session1.FrameRelations
public import BCHM.Session5.MovMulti
import BCHM.Session1.RealDegree
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.Dimension
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.RingTheory.HilbertSamuel.DimensionTheorem

section


/-! A common bound for local jet lengths and a growing lower bound for
the top intersection in a nontrivial nef direction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter IsLocalRing Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}

private theorem jetBound (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (h : ringKrullDim R ≤ n) (r : ℕ) (hr : 0 < r) :
    ∃ v : ℝ, ∀ᶠ m : ℕ in atTop, (Module.length R (R ⧸ maximalIdeal R ^ (m*r))).toNat *
        (n.factorial : ℝ) ≤ v * (m : ℝ)^n := by
  obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp
    (Ideal.height_ne_top (I := maximalIdeal R) (maximalIdeal.isMaximal R).ne_top)
  have hd' : ringKrullDim R = d := by
    rw [← maximalIdeal_height_eq_ringKrullDim, ← hd]
    norm_cast
  rw [hd'] at h
  have hdn : d ≤ n := by exact_mod_cast h
  obtain ⟨a,_,ha⟩ := ((ringKrullDim_eq_tfae (R := R) d).out 1 2).mp hd'
  obtain ⟨b,hb⟩ := eventually_atTop.mp ha
  let s := Finset.range (d+1)
  let A := ∑ i ∈ s, (a i).natAbs
  refine ⟨(A : ℝ) * r^n * n.factorial,?_⟩
  filter_upwards [eventually_gt_atTop b] with m hm
  let z := m*r-1
  have hmr : b < m*r := hm.trans_le (Nat.le_mul_of_pos_right _ hr)
  have h₁ : z+1 = m*r := Nat.sub_add_cancel (by omega)
  obtain ⟨p,hp,he⟩ := hb z (by omega)
  rw [h₁] at hp
  have hle : (p : ℤ) ≤ (m*r : ℕ)^n * (A : ℤ) := by
    rw [he,show (A : ℤ) = ∑ i ∈ s, ((a i).natAbs : ℤ) from Nat.cast_sum _ _,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h' : z.choose i ≤ (m*r)^n :=
      (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hdn)))
    exact (mul_le_mul_of_nonneg_left (Int.le_natAbs (a := a i)) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h') (Nat.cast_nonneg _))
  rw [hp,ENat.toNat_coe]
  have H : (p : ℝ) ≤ ((m : ℝ)*r)^n * A := by exact_mod_cast hle
  exact (mul_le_mul_of_nonneg_right H (Nat.cast_nonneg n.factorial)).trans_eq (by ring)

variable [alg : IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
include alg hx hp

private theorem monoTop (I : IntersectionForm X n) (A B : Fin n → Divisor X)
    (ha : ∀ i, AbsNef (A i)) (hb : ∀ i, AbsNef (B i)) (hd : ∀ i, AbsNef (B i-A i)) :
    I.value A ≤ I.value B := by
  let F (s : Finset (Fin n)) i := if i ∈ s then B i else A i
  have hn (s : Finset (Fin n)) (i) : AbsNef (F s i) := by
    unfold F
    split
    · exact hb _
    exact ha _
  have h (s : Finset (Fin n)) : I.value A ≤ I.value (F s) := by
    induction s using Finset.induction_on with
    | empty => simp [F]
    | @insert i s hi ih =>
      have h₁ : Function.update (F s) i (A i) = F s := by
        rw [show A i = F s i from by simp [F,hi], Function.update_eq_self]
      have h₂ : Function.update (F s) i (A i + (1:ℝ) • (B i - A i)) = F (insert i s) := by
        funext j
        by_cases e : j = i
        · subst j
          simp [F]
        simp [F,e]
      have h₃ : 0 ≤ I.value (Function.update (F s) i (B i - A i)) := by
        apply mixedNef hx hp
        intro j
        by_cases e : j = i
        · simpa [e] using hd i
        simpa only [Function.update_of_ne e] using hn s j
      have hlin := I.linear (F s) i (A i) (B i - A i) 1
        (fun j => (hn s j).1) (ha i).1 (hd i).1
      rw [h₁,h₂,one_mul] at hlin
      rw [hlin]
      exact ih.trans (le_add_of_nonneg_right h₃)
  simpa [F] using h Finset.univ

theorem largeJet (I : IntersectionForm X (n+1)) (L H : Divisor X)
    (hl : AbsNef L) (hh : AbsAmple H) (hh' : AbsNef H) (hnt : ¬ AbsTrivial L)
    (x : X.S) (hc : IsClosed ({x} : Set X.S)) (r : ℕ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ m : ℕ, N < m → ∀ D : Divisor X, AbsAmple D → AbsNef D → Cartier D →
      AbsNef (D - m • L) → AbsNef (D-H) →
      ∃ (j : ℕ) (t : X.F), 0 < j ∧ t ≠ 0 ∧ IsSection (j • D) ⊤ 1 t ∧
        ∃ f : X.F, LocalEquation (j • D) x f ∧
          ∃ a : X.S.presheaf.stalk x, a ∈ maximalIdeal _ ^ (j*r) ∧
            algebraMap (X.S.presheaf.stalk x) X.S.functionField a = t*f := by
  let A : Fin (n+1) → Divisor X := Fin.cons L (fun _ : Fin n => H)
  have hpos : 0 < I.value A := by
    refine lt_of_le_of_ne (mixedNef hx hp I A ?_) fun he =>
      hnt (nefMixedZero hx hp I H L hh hl he.symm)
    simp [A,Fin.forall_fin_succ,hl,hh']
  have hdim : ringKrullDim (X.S.presheaf.stalk x) ≤ (↑(n+1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_stalk_eq_coheight,← I.dimension,topologicalKrullDim,
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.S))]
    exact Order.coheight_le_krullDim _
  obtain ⟨v,hv⟩ := jetBound _ hdim r hr
  obtain ⟨N,hN⟩ := exists_nat_gt (v/I.value A)
  refine ⟨N,fun m hm D ha hD hcar hd hd' => ?_⟩
  have hlt : v < (m : ℝ)*I.value A := (div_lt_iff₀ hpos).mp (hN.trans (by exact_mod_cast hm))
  let E : Fin (n+1) → Divisor X := Fin.cons (m • L) (fun _ : Fin n => H)
  have he : I.value E = (m : ℝ) * I.value A := by
    have hlin := I.linear A 0 L L m (by simp [A,Fin.forall_fin_succ,hl.1,hh'.1]) hl.1 hl.1
    have hlin' := I.linear A 0 L ((m:ℝ) • L) 1 (by simp [A,Fin.forall_fin_succ,hl.1,hh'.1])
      hl.1 (Session1.realSmul hl.1 _)
    simp only [one_smul,one_mul] at hlin'
    have hh := add_left_cancel (hlin'.symm.trans hlin)
    simpa only [A,E,Fin.update_cons_zero,Nat.cast_smul_eq_nsmul] using hh
  have hm' : AbsNef (m • L) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    refine ⟨Session1.realSmul hl.1 _,fun C => ?_⟩
    rw [Session1.degree_smul hx C hl.1]
    exact mul_nonneg (Nat.cast_nonneg _) (hl.2 C)
  have hle := monoTop hx hp I E (fun _ => D)
    (by simp [E,Fin.forall_fin_succ,hm',hh']) (fun _ => hD)
    (by simp [E,Fin.forall_fin_succ,hd,hd'])
  rw [he] at hle
  obtain ⟨j,hj,t,ht,hs,hg⟩ := ((eventually_gt_atTop 0).and
    (highOrderSections hx hp I D ha hcar x hc r ⟨v,hlt.trans_le hle,hv⟩)).exists
  refine ⟨j,t,hj,ht,?_,hg⟩
  simpa only [unroundedSectionTest _ _ _ _ ht,Nat.cast_one,one_mul,Finsupp.smul_apply,
    nsmul_eq_mul] using hs

end BCHM.BB

end
end

section


/-! Restricting a prescribed jet to each branch of a parametrized curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB
open Session1
variable {k : Type u} [Field k] {X Y : Variety k} {D : Divisor X}

private theorem localPower {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [IsNoetherianRing B] (f : A →+* B) [IsLocalHom f] (h : f.QuasiFinite) :
    ∃ e : ℕ, 0 < e ∧ maximalIdeal B ^ e ≤ (maximalIdeal A).map f := by
  let : Algebra A B := f.toAlgebra
  have : Algebra.QuasiFinite A B := h
  have hd := Algebra.QuasiFinite.isDiscrete_comap_preimage_singleton (S := B) (closedPoint A)
  have hl : maximalIdeal B ≤ ((maximalIdeal A).map f).radical := by
    rw [Ideal.radical_eq_sInf,le_sInf_iff]
    rintro P ⟨h₁,h₂⟩
    let p : PrimeSpectrum B := ⟨P,h₂⟩
    have he : p = closedPoint B := by
      apply hd.eq_of_specializes ((PrimeSpectrum.le_iff_specializes p (closedPoint B)).mp
        (le_maximalIdeal h₂.ne_top))
      · apply PrimeSpectrum.ext
        change Ideal.comap f P = maximalIdeal A
        exact le_antisymm (le_maximalIdeal_of_isPrime _)
          (Ideal.map_le_iff_le_comap.mp h₁)
      exact PrimeSpectrum.ext (maximalIdeal_comap f)
    exact (congrArg PrimeSpectrum.asIdeal he).ge
  obtain ⟨d,hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hl
    (maximalIdeal B).fg_of_isNoetherianRing
  exact ⟨d+1,Nat.succ_pos d,(Ideal.pow_le_pow_right (Nat.le_succ _)).trans hd⟩

private theorem powerOrder (C : Curve X) (P : Prime C.T)
    (a : C.T.S.presheaf.stalk P.val) (ha : a ≠ 0) (m : ℕ)
    (hm : a ∈ maximalIdeal _ ^ m) :
    (m : ℤ) ≤ ord P (algebraMap _ C.T.S.functionField a) := by
  have := primeStalkDVR C.normal P
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (C.T.S.presheaf.stalk P.val)
  rw [ht.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm
  obtain ⟨v,hv⟩ := hm
  have hv' : v ≠ 0 := by intro e; apply ha; rw [hv,e,mul_zero]
  rw [hv,map_mul,map_pow,ord,Scheme.ord_mul
    (pow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero ht.ne_zero))
    (Scheme.algebraMap_functionField_ne_zero hv'),Scheme.ord_pow,
    Scheme.ord_algebraMap_irreducible ht,mul_one]
  exact le_add_of_nonneg_right (Scheme.ord_algebraMap_nonneg hv')

def BranchOrder (C : Curve X) (x : X.S) (e : ℕ) (w : Prime C.T →₀ ℕ) : Prop :=
  ∀ P : Prime C.T, w P ≠ 0 → C.f P.val = x ∧
    Ideal.map (C.f.stalkMap P.val).hom (maximalIdeal _ ^ e) ≤ maximalIdeal _ ^ w P

theorem restrictJet [IsAlgClosed k] (hx : IsNormal X.S) (hd : Cartier D)
    {s : X.F} (hs : s ≠ 0) (hsec : IsSection D ⊤ 1 s) (x : X.S)
    (f : X.F) (hf : LocalEquation D x f) (e t : ℕ) (a : X.S.presheaf.stalk x)
    (ha : a ∈ maximalIdeal _ ^ (e*t))
    (hι : algebraMap (X.S.presheaf.stalk x) X.S.functionField a = s*f)
    (C : Curve X) (hg : GeneratesAt D 1 s (C.f (genericPoint C.T.S)))
    (w : Prime C.T →₀ ℕ) (hw : BranchOrder C x e w) :
    (t : ℝ) * (w.sum (fun _ i => i) : ℕ) ≤ degree C D := by
  obtain ⟨G,hG⟩ := restrictCartier_exists hx C.f hd
  rw [(degreeRestriction C D (realCartier hd) hx).2 G
    ⟨1,fun _ => 1,fun _ => D,fun _ => G,fun _ => hG,by simp,by simp⟩]
  obtain ⟨_,_,u,v,⟨U,hU,hu,hu'⟩,hv,hG⟩ := hG
  let η := genericPoint C.T.S
  obtain ⟨_,V,hV,hg⟩ := hg
  obtain ⟨b,hb,hb'⟩ := germ_unit_of_order_zero hx (V := U ⊓ V)
    ⟨hU,hV⟩ (s*u) (mul_ne_zero hs hu) (fun P hp => by
      have h := hg P hp.2
      rw [Nat.cast_one,one_mul,hu' P hp.1,← Int.cast_add] at h
      rw [ord,Scheme.ord_mul hs hu]
      exact_mod_cast h)
  let z := C.f.stalkMap η b
  have hz : z ≠ 0 := (hb.map (C.f.stalkMap η).hom).ne_zero
  have hres : RestrictsFunction C.f (s*u) z := ⟨b,hb',rfl⟩
  obtain ⟨H,hH,_⟩ := principalExists (z/v) (div_ne_zero hz hv)
  have lower (P : Prime C.T) : (t : ℝ)*w P ≤ (H+G) P := by
    obtain ⟨r,q,⟨W,hW,hr,hr'⟩,hq,hq0,hGP⟩ := hG P
    obtain ⟨c,hc⟩ := germ_of_order_nonneg hx hW (s*r) (fun Q hQ => by
      have h := (unroundedSectionTest D ⊤ 1 _ hs).mp hsec Q trivial
      rw [Nat.cast_one,one_mul,hr' Q hQ,← Int.cast_add] at h
      rw [ord,Scheme.ord_mul hs hr]
      exact_mod_cast h)
    have heq := restrict_mul hres hq
    rw [mul_assoc,mul_div_cancel₀ _ hu] at heq
    have hc' := restrict_germ C.f P.val c
    rw [hc] at hc'
    have hcomp := restrict_unique hc' heq
    have hc0 : C.f.stalkMap P.val c ≠ 0 := by
      intro h
      rw [h,map_zero] at hcomp
      exact mul_ne_zero hz hq0 hcomp.symm
    have he : (H+G) P =
        (ord P (algebraMap _ C.T.S.functionField (C.f.stalkMap P.val c)) : ℝ) := by
      rw [Finsupp.add_apply,hH.2,hGP,hcomp,ord,ord,ord,Scheme.ord_div _ hz hv,
        Scheme.ord_mul hv hq0,Scheme.ord_mul hz hq0,Int.cast_sub,Int.cast_add,Int.cast_add]
      ring
    rw [he,mul_comm]
    suffices he : C.f.stalkMap P.val c ∈ maximalIdeal _ ^ (w P*t) by
      exact_mod_cast powerOrder C P _ hc0 (w P*t) he
    by_cases hw0 : w P = 0
    · simp [hw0]
    obtain ⟨hy,hy'⟩ := hw P hw0
    subst x
    obtain ⟨d,_,hd'⟩ := ratio_unit hx (show LocalEquation D (C.f P.val) r from
      ⟨W,hW,hr,hr'⟩) hf
    obtain ⟨_,_,hf0,_⟩ := hf
    have hca : c = a*d := by
      apply FaithfulSMul.algebraMap_injective _ X.S.functionField
      rw [hc,map_mul,hι,hd',mul_assoc,mul_div_cancel₀ _ hf0]
    have hle := pow_le_pow_left' hy' t
    rw [← Ideal.map_pow,← pow_mul,← pow_mul] at hle
    apply hle
    exact Ideal.mem_map_of_mem _ (by rw [hca]; exact Ideal.mul_mem_right _ _ ha)
  have he : total C.T (H+G) = total C.T G := by rw [map_add,degree_principal C hH,zero_add]
  change _ ≤ total C.T G
  rw [← he,total_eq,Finsupp.sum,Finsupp.sum,Nat.cast_sum,Finset.mul_sum]
  have hsub : (H+G).support ⊆ w.support ∪ (H+G).support := Finset.subset_union_right
  rw [Finset.sum_subset hsub (fun P _ hp => Finsupp.notMem_support_iff.mp hp)]
  exact (Finset.sum_le_sum fun P _ => lower P).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun P _ _ => (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (lower P)))

variable (f : Y.S ⟶ X.S) [AlgebraicGeometry.IsFinite f] (hf : f ≫ X.toSpec = Y.toSpec)

abbrev forwardCurve (f : Y.S ⟶ X.S) [AlgebraicGeometry.IsFinite f] (hf : f ≫ X.toSpec = Y.toSpec)
    (C : Curve Y) : Curve X where
  T := C.T
  normal := C.normal
  dim := C.dim
  proper := C.proper
  f := C.f ≫ f
  overK := by rw [Category.assoc,hf,C.overK]
  nonconstant := by
    by_contra hn
    push Not at hn
    let η := genericPoint C.T.S
    have he (y : C.T.S) : C.f η = C.f y :=
      (f.isDiscrete_preimage_singleton (f (C.f η))).eq_of_specializes
        ((genericPoint_specializes y).map C.f.continuous) rfl (hn y η)
    obtain ⟨a,b,hab⟩ := C.nonconstant
    exact hab ((he a).symm.trans (he b))

theorem forwardDegree [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {G : Divisor Y} (h : Restricts f D G) (C : Curve Y) :
    degree (forwardCurve f hf C) D = degree C G := by
  obtain ⟨r,c,A,B,hA,hD,hG⟩ := h
  let E := forwardCurve f hf C
  have hd : RCartier D := ⟨r,c,A,fun i => (hA i).1,hD⟩
  have hg : RCartier G := ⟨r,c,B,fun i => (hA i).2.1,hG⟩
  choose H hH using fun i => restrictCartier_exists hx E.f (hA i).1
  rw [(degreeRestriction E D hd hx).2 _ ⟨r,c,A,H,hH,hD,rfl⟩,
    (degreeRestriction C G hg hy).2 _ ⟨r,c,B,H,fun i => restrictCartierThrough hx
      (g := C.f) (hA i) (hH i),hG,rfl⟩] <;> rfl

theorem branchExponent (y : Y.S) :
    ∃ e : ℕ, 0 < e ∧ ∀ C : Curve Y, ∀ w : Prime C.T →₀ ℕ,
      (∀ P : Prime C.T, ∀ t ∈ maximalIdeal (X.S.presheaf.stalk (f (C.f P.val))),
        (C.f ≫ f).stalkMap P.val t ∈ maximalIdeal _ ^ w P) →
      BranchOrder C y e (w.filter fun P => C.f P.val = y) := by
  obtain ⟨e,he,hle⟩ := localPower (f.stalkMap y).hom (f.quasiFiniteAt y)
  refine ⟨e,he,fun C w hw P hP => ?_⟩
  have hpy : C.f P.val = y := by
    by_contra h
    exact hP (Finsupp.filter_apply_neg _ _ h)
  simp only [Finsupp.filter_apply, if_pos hpy]
  subst y
  refine ⟨rfl,(Ideal.map_mono hle).trans ?_⟩
  rw [Ideal.map_map,Ideal.map_le_iff_le_comap]
  intro t ht
  have hh := hw P t ht
  rw [Scheme.Hom.stalkMap_comp] at hh
  exact hh

theorem sumBranches (x : X.S) (S : Finset Y.S) (hS : ∀ y, y ∈ S ↔ f y = x)
    (C : Curve Y) (w : Prime C.T →₀ ℕ) (hw : ∀ P : Prime C.T, f (C.f P.val) ≠ x → w P = 0) :
    ∑ y ∈ S, (w.filter fun P => C.f P.val = y).sum (fun _ i => i) = w.sum (fun _ i => i) := by
  simp only [Finsupp.sum_filter_index,Finsupp.support_filter,Finset.sum_filter]
  rw [Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P hP => ?_
  have h : C.f P.val ∈ S := (hS _).mpr <|
    Classical.byContradiction fun hn => (Finsupp.mem_support_iff.mp hP) (hw P hn)
  simp [h]

variable [alg : IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
include alg hx hp

theorem branchSlope {n : ℕ} (I : IntersectionForm X (n+1)) (L H : Divisor X)
    (hl : AbsNef L) (hh : AbsAmple H) (hh' : AbsNef H) (hnt : ¬ AbsTrivial L)
    (x : X.S) (hc : IsClosed ({x} : Set X.S)) (e r : ℕ) (he : 0 < e) (hr : 0 < r)
    (happ : ∀ N : ℕ, ∃ (m : ℕ) (D : Divisor X), N < m ∧ AbsAmple D ∧ AbsNef D ∧
      Cartier D ∧ AbsNef (D - m • L) ∧ AbsNef (D-H) ∧
      ∀ C : Curve X, degree C D ≤ m*degree C L + 4*degree C H) :
    ∃ U : X.S.Opens, genericPoint X.S ∈ U ∧ ∀ᶠ m : ℕ in Filter.atTop,
      ∀ C : Curve X, C.f (genericPoint C.T.S) ∈ U → ∀ w, BranchOrder C x e w →
        (r : ℝ)*(w.sum (fun _ i => i) : ℕ) ≤ m*degree C L + 4*degree C H := by
  obtain ⟨N,hN⟩ := largeJet hx hp I L H hl hh hh' hnt x hc (e*r) (Nat.mul_pos he hr)
  obtain ⟨m,D,hm,ha,hD,hd,hd₁,hd₂,hle⟩ := happ N
  obtain ⟨j,t,hj,ht,hs,f,hf,a,ha',hι⟩ := hN m hm D ha hD hd hd₁ hd₂
  obtain ⟨U,hU,_,heq⟩ := equationOfOrder (j • D) (genericPoint X.S) t⁻¹
    (inv_ne_zero ht) (fun P hP => by
      have he : P.val = genericPoint X.S := (hP.antisymm (genericPoint_specializes _)).eq
      have h := P.property
      rw [he,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at h
      exact (zero_ne_one h).elim)
  refine ⟨U,hU,?_⟩
  filter_upwards [Filter.eventually_ge_atTop m] with l hlm
  intro C hg w hw
  have hg' : GeneratesAt (j • D) 1 t (C.f (genericPoint C.T.S)) :=
    ⟨ht,U,hg,fun P hP => by simp [heq P hP,ord,Scheme.ord_inv]⟩
  have hjd : Cartier (j • D) := by
    obtain ⟨_,hg⟩ := restrictCartier_exists hx (𝟙 X.S) hd
    exact (restrict_nat hg j).1
  rw [mul_left_comm j e] at ha'
  have hb := restrictJet hx hjd ht hs x f hf e (j*r) a ha' hι C hg' w hw
  rw [Nat.cast_mul,mul_assoc,← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx C hD.1] at hb
  have hle' := (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hj : (0:ℝ) < j)).mp hb
  exact (hle'.trans (hle C)).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlm) (hl.2 C)) _)

end BCHM.BB

end
end

section


/-! Passage to the finite normalization of the subvariety in the slope induction. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB
variable {k : Type u} [Field k] {X Y T : Variety k}

open Scheme.IdealSheafData in
private theorem throughClosed (j : T.S ⟶ X.S) [IsClosedImmersion j]
    (C : Curve X) (hC : Set.range C.f ⊆ Set.range j) :
    ∃ h : C.T.S ⟶ T.S, h ≫ j = C.f := by
  have he : j.ker ≤ C.f.ker := by
    rw [← map_bot C.f,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    exact hC.trans j.range_subset_ker_support
  exact ⟨_,IsClosedImmersion.lift_fac j C.f he⟩

private theorem liftedCurve (j : T.S ⟶ X.S) [IsClosedImmersion j] (hj : ProjectiveOver j)
    (q : Y.S ⟶ T.S) [AlgebraicGeometry.IsFinite q]
    (O : T.S.Opens) [IsIso (q ∣_ O)] (C : Curve X) (hC : Set.range C.f ⊆ Set.range j)
    (hu : C.f (genericPoint C.T.S) ∉ j '' (O : Set T.S)ᶜ) :
    ∃ h : C.T.S ⟶ Y.S, h ≫ q ≫ j = C.f := by
  obtain ⟨g,hg⟩ := throughClosed j C hC
  let D : Curve T := ⟨C.T,C.normal,C.dim,C.proper,g,
    by rw [← hj.2,← Category.assoc,hg,C.overK],by
      obtain ⟨a,b,hab⟩ := C.nonconstant
      exact ⟨a,b,fun e => hab (by rw [← hg,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,e])⟩⟩
  have hmem : D.f (genericPoint D.T.S) ∈ O := by
    by_contra h
    exact hu ⟨_,h,(congrArg (fun f : C.T.S ⟶ X.S => f (genericPoint C.T.S)) hg)⟩
  obtain ⟨f,hf⟩ := NV.liftCurveOverOpen D q O hmem
  exact ⟨f,by rw [← Category.assoc,hf]; exact hg⟩

private theorem existsDimension (Y : Variety k) (h : 0 < topologicalKrullDim Y.S) :
    ∃ n : ℕ, topologicalKrullDim Y.S = ↑(n+1 : ℕ) := by
  have : LocallyOfFiniteType Y.toSpec := by
    obtain ⟨_,i,_,_,hi⟩ := Y.quasiProjective
    rw [← hi]; infer_instance
  have := Y.compact
  have he : topologicalKrullDim Y.S = (((topologicalKrullDim Y.S).unbotD 0).toNat : WithBot ℕ∞) :=
    eq_natCast_unbotD_toNat (fun h =>
      ((topologicalKrullDim_eq_bot_iff_isEmpty Y.S).mp h).false (genericPoint Y.S))
    (topologicalKrullDim_ne_top_of_locallyOfFiniteType k Y.toSpec)
  generalize (((topologicalKrullDim Y.S).unbotD 0).toNat) = m at he
  cases m with
  | zero => simp [he] at h
  | succ m => exact ⟨m,he⟩

theorem finiteModel (hp : IsHProjective X.toSpec) (V : Set X.S) (hv : IsClosed V)
    (hi : IsIrreducible V) (hd : 0 < topologicalKrullDim V) :
    ∃ (Y : Variety k) (f : Y.S ⟶ X.S) (hfin : AlgebraicGeometry.IsFinite f)
      (hf : f ≫ X.toSpec = Y.toSpec) (n : ℕ), IsNormal Y.S ∧ IsHProjective Y.toSpec ∧
      topologicalKrullDim Y.S = ↑(n+1 : ℕ) ∧ Set.range f = V ∧
      ∀ U : Y.S.Opens, genericPoint Y.S ∈ U →
        ∃ Z : Set X.S, IsClosed Z ∧ Z ⊂ V ∧
          ∀ C : Curve X, Set.range C.f ⊆ V → ¬ Set.range C.f ⊆ Z →
            ∃ E : Curve Y, forwardCurve f hf E = C ∧ E.f (genericPoint E.T.S) ∈ U := by
  obtain ⟨η,hη⟩ := QuasiSober.sober hi hv
  obtain ⟨T,j,hj,hi',hV⟩ := NV.pointClosure η
  have hv' : Set.range j = V := hV.trans hη.def
  obtain ⟨Y,a,hy,hfin⟩ := Resolution.normalization T
  let f := a.f ≫ j
  have hf : f ≫ X.toSpec = Y.toSpec := by rw [show f = a.f ≫ j from rfl,Category.assoc,hj.2,a.projective.2]
  have hf' : Set.range f = V := by
    rw [show f = a.f ≫ j from rfl,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
      Set.range_eq_univ.mpr (Resolution.surjective a),Set.image_univ,hv']
  have hdim : topologicalKrullDim Y.S = topologicalKrullDim V := by
    rw [a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap]
    exact (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hv')).isHomeomorph.topologicalKrullDim_eq
  obtain ⟨n,hn⟩ := existsDimension Y (hd.trans_eq hdim.symm)
  have hpY : IsHProjective Y.toSpec := by
    rw [← hf]
    exact IsProjectiveMorphism.comp (Resolution.finiteProjective f) hp
  refine ⟨Y,f,inferInstance,hf,n,hy,hpY,hn,hf',?_⟩
  intro U hU
  obtain ⟨O,hO,ho⟩ := NV.isoOpenOfBirational a.f a.birational
  let Z := j '' (O : Set T.S)ᶜ ∪ f '' (U : Set Y.S)ᶜ
  have hz : IsClosed Z := (j.isClosedMap _ O.isOpen.isClosed_compl).union
    (f.isClosedMap _ U.isOpen.isClosed_compl)
  refine ⟨Z,hz,⟨Set.union_subset ((Set.image_subset_range _ _).trans hv'.le)
    ((Set.image_subset_range _ _).trans hf'.le),?_⟩,?_⟩
  · intro hz'
    have hm : f (genericPoint Y.S) ∈ V := hf'.le (Set.mem_range_self _)
    rcases hz' hm with ⟨x,hx,hx'⟩ | ⟨y,hy,hy'⟩
    · have he : x = a.f (genericPoint Y.S) := j.isClosedEmbedding.injective hx'
      obtain ⟨v,hv⟩ := Resolution.surjective a (genericPoint T.S)
      have hη : a.f (genericPoint Y.S) = genericPoint T.S :=
        (((genericPoint_specializes v).map a.f.continuous).antisymm
          (hv.symm ▸ genericPoint_specializes _)).eq.trans hv
      rw [hη] at he
      obtain ⟨t,ht⟩ := hO
      exact hx (he.symm ▸ (genericPoint_specializes t).mem_open O.isOpen ht)
    · have he : genericPoint Y.S = y :=
        (f.isDiscrete_preimage_singleton (f (genericPoint Y.S))).eq_of_specializes
          (genericPoint_specializes _) rfl hy'
      exact hy (he ▸ hU)
  intro C hC hZ
  have hn : C.f (genericPoint C.T.S) ∉ Z := by
    intro h
    exact hZ (Set.range_subset_iff.mpr fun y =>
      ((genericPoint_specializes y).map C.f.continuous).mem_closed hz h)
  obtain ⟨g,hg⟩ := liftedCurve j hj a.f O C (hC.trans hv'.ge)
    (fun h => hn (Or.inl h))
  change g ≫ f = C.f at hg
  have hg' : g ≫ Y.toSpec = C.T.toSpec := by rw [← hf,← Category.assoc,hg,C.overK]
  obtain ⟨x,y,hxy⟩ := C.nonconstant
  let E : Curve Y := ⟨C.T,C.normal,C.dim,C.proper,g,hg',x,y,fun e => hxy
    (by rw [← hg]; simp only [Scheme.Hom.comp_apply,e])⟩
  refine ⟨E,?_,?_⟩
  · cases C
    simpa only [forwardCurve,E,Curve.mk.injEq,heq_eq_eq,true_and] using hg
  by_contra h
  exact hn (Or.inr ⟨_,h,congrArg (fun l : C.T.S ⟶ X.S => l (genericPoint C.T.S)) hg⟩)

end BCHM.BB

end
end

section


/-! Nonvanishing charts pull back along an affine morphism. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BB
open Session1
variable {k : Type u} [Field k] {X Y T : Variety k} {D : Divisor X} {E : Divisor Y}
    {x : X.S} {s a : X.F} {f : Y.S ⟶ X.S} {π : X.S ⟶ T.S}

private theorem unitInFrame (hx : IsNormal X.S) (ha : LocalEquation D x a)
    (hs : s ≠ 0) (b : X.S.presheaf.stalk x)
    (hb : algebraMap _ X.S.functionField b = s*a) :
    GeneratesAt D 1 s x ↔ IsUnit b := by
  obtain ⟨U,hU,ha,hD⟩ := ha
  constructor
  · rintro ⟨_,V,hV,hg⟩
    obtain ⟨v,hv,hv'⟩ := germ_unit_of_order_zero hx (V := U ⊓ V) ⟨hU,hV⟩ (s*a) (mul_ne_zero hs ha)
      (fun P hp => by
        have h := hg P hp.2
        rw [Nat.cast_one,one_mul,hD P hp.1,← Int.cast_add] at h
        rw [ord,Scheme.ord_mul hs ha]
        exact_mod_cast h)
    rwa [FaithfulSMul.algebraMap_injective _ _ (hb.trans hv'.symm)]
  intro hu
  obtain ⟨V,hV,_,he⟩ := equationOfOrder (0 : Divisor X) x (s*a) (mul_ne_zero hs ha)
    (fun P hp => by
      have h := hu.map (X.S.presheaf.stalkSpecializes hp).hom
      have h' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (X.S.presheaf.stalkSpecializes_comp (genericPoint_specializes P.val) hp)) b
      rw [← hb,ord,← show algebraMap _ X.S.functionField
        (X.S.presheaf.stalkSpecializes hp b) = algebraMap _ X.S.functionField b from h',
        Scheme.ord_algebraMap_eq_zero_of_isUnit h]
      simp)
  refine ⟨hs,U ⊓ V,⟨hU,hV⟩,fun P hp => ?_⟩
  have h := he P hp.2
  rw [ord,Scheme.ord_mul hs ha,Int.cast_add,Finsupp.zero_apply] at h
  rw [Nat.cast_one,one_mul,hD P hp.1]
  exact h.symm

private theorem pullFrame (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (h : RestrictsCartier f D E) (U : X.S.Opens) (hs : IsSection D U 1 s)
    (hU : f (genericPoint Y.S) ∈ U) (hg : GeneratesAt D 1 s (f (genericPoint Y.S))) :
    ∃ w : Y.F, IsSection E (f ⁻¹ᵁ U) 1 w ∧
      ∀ y, f y ∈ U → (GeneratesAt E 1 w y ↔ GeneratesAt D 1 s (f y)) := by
  have hs0 := hg.1
  have reg (y : Y.S) (hyU : f y ∈ U) (a : X.F) (ha : LocalEquation D (f y) a) :
      ∃ b : X.S.presheaf.stalk (f y), algebraMap _ X.S.functionField b = s*a := by
    obtain ⟨V,hV,ha,hD⟩ := ha
    apply germ_of_order_nonneg hx (V := U ⊓ V) ⟨hyU,hV⟩
    intro P hp
    have h := (unroundedSectionTest _ _ _ _ hs0).mp hs P hp.1
    rw [Nat.cast_one,one_mul,hD P hp.2,← Int.cast_add] at h
    rw [ord,Scheme.ord_mul hs0 ha]
    exact_mod_cast h
  obtain ⟨hd,_,t,r,ht,hr,hE⟩ := h
  let η := genericPoint Y.S
  obtain ⟨u,hu⟩ := reg η hU t ht
  let z := f.stalkMap η u
  have hz : z ≠ 0 := (((unitInFrame hx ht hs0 u hu).mp hg).map (f.stalkMap η).hom).ne_zero
  have hw : z/r ≠ 0 := div_ne_zero hz hr
  have hz' : RestrictsFunction f (s*t) z := ⟨u,hu,rfl⟩
  have loc (y : Y.S) (hyU : f y ∈ U) :
      ∃ (a : Y.F) (v : Y.S.presheaf.stalk y), LocalEquation E y a ∧
        algebraMap _ Y.S.functionField v = (z/r)*a ∧
        (GeneratesAt D 1 s (f y) ↔ IsUnit v) := by
    obtain ⟨V,c,hV,hc,hc'⟩ := hd (f y)
    have hη := (genericPoint_specializes y).mem_open (f ⁻¹ᵁ V).isOpen hV
    obtain ⟨d,hd,hd0⟩ := restrict_ratio hx ⟨V,hη,hc,hc'⟩ ht
    obtain ⟨v,hv⟩ := reg y hyU c ⟨V,hV,hc,hc'⟩
    refine ⟨r*d,f.stalkMap y v,⟨f ⁻¹ᵁ V,hV,mul_ne_zero hr hd0,fun P hp => ?_⟩,?_,?_⟩
    · obtain ⟨a,b,ha,hb,hb0,hP⟩ := hE P
      have he := order_agreement hx P ha ⟨V,hp,hc,hc'⟩ hc hb hd hd0
      rw [hP,ord,ord,Scheme.ord_mul hr hb0,Scheme.ord_mul hr hd0]
      exact congrArg (fun i : ℤ => ((ord P r + i : ℤ) : ℝ)) he
    · have hm := restrict_germ f y v
      rw [hv] at hm
      have ht0 : t ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht; exact h
      have he := restrict_mul hz' hd
      rw [mul_assoc,mul_div_cancel₀ _ ht0] at he
      rw [restrict_unique hm he,← mul_assoc,div_mul_cancel₀ _ hr]
    rw [unitInFrame hx ⟨V,hV,hc,hc'⟩ hs0 v hv]
    exact (isUnit_map_iff (f.stalkMap y).hom v).symm
  refine ⟨z/r,(unroundedSectionTest _ _ _ _ hw).mpr ?_,fun y hyU => ?_⟩
  · intro P hp
    obtain ⟨a,v,⟨V,hV,ha,hE'⟩,hv,_⟩ := loc P.val hp
    have hv0 : v ≠ 0 := by intro h; apply mul_ne_zero hw ha; rw [← hv,h,map_zero]
    have h := Scheme.ord_algebraMap_nonneg (X := Y.S) (x := P.val) hv0
    rw [hv,Scheme.ord_mul hw ha] at h
    rw [Nat.cast_one,one_mul,hE' P hV,ord,ord]
    exact_mod_cast h
  obtain ⟨a,v,ha,hv,he⟩ := loc y hyU
  exact (unitInFrame hy ha hw v hv).trans he.symm

theorem affineAmple (hx : IsNormal X.S) (hy : IsNormal Y.S)
    [IsAffineHom f] (h : AmpleCartier π D) (he : RestrictsCartier f D E) :
    AmpleCartier (f ≫ π) E := by
  refine ⟨he.2.1,fun V y hyV => ?_⟩
  obtain ⟨m,s,U,hm,hs,hU,ha,hu⟩ := h.2 V (f y) hyV
  have hη := (genericPoint_specializes y).mem_open (f ⁻¹ᵁ U).isOpen hU
  obtain ⟨hv,hg⟩ := (hu _).mp hη
  have hgen (x : X.S) : GeneratesAt (m • D) 1 s x ↔ GeneratesAt D m s x := by
    simp [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul]
  have hs' : IsSection (m • D) (π ⁻¹ᵁ V.val) 1 s := by
    simpa only [unroundedSectionTest _ _ _ _ hg.1,Finsupp.smul_apply,nsmul_eq_mul,
      Nat.cast_one,one_mul] using hs
  obtain ⟨w,hw,hwe⟩ := pullFrame hx hy (restrict_nat he m) _ hs' hv ((hgen _).mpr hg)
  refine ⟨m,w,f ⁻¹ᵁ U,hm,?_,hU,ha.preimage f,fun z => ?_⟩
  · simpa [IsSection,Finsupp.smul_apply,nsmul_eq_mul] using hw
  change f z ∈ U ↔ π (f z) ∈ V.val ∧ _
  rw [hu,← hgen]
  refine and_congr_right fun hz => ?_
  simpa [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul] using (hwe z hz).symm

end BCHM.BB

end
end

section


/-! All branches of a finite normalization contribute to the point order. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
    (f : Y.S ⟶ X.S) [AlgebraicGeometry.IsFinite f] (hf : f ≫ X.toSpec = Y.toSpec)

private theorem closedAbove (x : X.S) (hc : IsClosed ({x} : Set X.S)) (y : Y.S) (hy : f y = x) :
    IsClosed ({y} : Set Y.S) := by
  apply isClosed_of_closure_subset
  intro z hz
  have h : y ⤳ z := specializes_iff_mem_closure.mpr hz
  have hz' := (h.map f.continuous).mem_closed hc (show f y ∈ ({x} : Set X.S) from hy)
  exact ((f.isDiscrete_preimage_singleton x).eq_of_specializes h hy hz').symm

theorem allBranches {n : ℕ} (hy : IsNormal Y.S) (hp : IsHProjective Y.toSpec)
    (I : IntersectionForm Y (n+1)) (L H : Divisor Y)
    (hl : AbsNef L) (hh : AbsAmple H) (hh' : AbsNef H) (hnt : ¬ AbsTrivial L)
    (x : X.S) (hc : IsClosed ({x} : Set X.S)) (hm : x ∈ Set.range f)
    (c : ℝ) (F : Curve Y → ℝ) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hb : ∀ C : Curve Y, δ * (4*degree C H) ≤ F C)
    (happ : ∀ N : ℕ, ∃ (m : ℕ) (D : Divisor Y), N < m ∧ AbsAmple D ∧ AbsNef D ∧
      Cartier D ∧ AbsNef (D - m • L) ∧ AbsNef (D-H) ∧
      ∀ C : Curve Y, degree C D ≤ m*degree C L + 4*degree C H) :
    ∃ U : Y.S.Opens, genericPoint Y.S ∈ U ∧ ∀ᶠ m : ℕ in atTop, ∀ C : Curve Y,
      C.f (genericPoint C.T.S) ∈ U → ∀ i : ℕ, NV.pointOrder (forwardCurve f hf C) x i →
        c*i ≤ m*degree C L + F C := by
  let S := (f.finite_preimage_singleton x).toFinset
  have hs (y : Y.S) : y ∈ S ↔ f y = x := Set.Finite.mem_toFinset _
  have hne : S.Nonempty := by obtain ⟨y,hy⟩ := hm; exact ⟨y,(hs y).mpr hy⟩
  obtain ⟨r,hr⟩ := exists_nat_gt (max ((S.card:ℝ)*c/δ) 0)
  have hr' : 0 < r := Nat.cast_pos.mp ((le_max_right _ _).trans_lt hr)
  have hrc : (S.card : ℝ) * c ≤ δ*r := by
    rw [mul_comm δ]
    exact ((div_lt_iff₀ hd).mp ((le_max_left _ _).trans_lt hr)).le
  let wsum (C : Curve Y) (w : Prime C.T →₀ ℕ) (y : Y.S) :=
    (w.filter fun P => C.f P.val = y).sum (fun _ i => i)
  have main (T : Finset Y.S) (ht : T ⊆ S) :
      ∃ U : Y.S.Opens, genericPoint Y.S ∈ U ∧ ∀ᶠ m : ℕ in atTop, ∀ C : Curve Y,
        C.f (genericPoint C.T.S) ∈ U → ∀ w : Prime C.T →₀ ℕ,
        (∀ P : Prime C.T, ∀ t ∈ IsLocalRing.maximalIdeal (X.S.presheaf.stalk (f (C.f P.val))),
          (C.f ≫ f).stalkMap P.val t ∈ IsLocalRing.maximalIdeal _ ^ w P) →
        δ*r*((∑ y ∈ T, wsum C w y : ℕ) : ℝ) ≤ T.card*(m*degree C L + F C) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨⊤,trivial,Eventually.of_forall fun _ _ _ _ _ => by simp⟩
    | @insert y T hyT ih =>
      obtain ⟨V,hV,hv⟩ := ih (Finset.subset_insert _ _ |>.trans ht)
      obtain ⟨e,he,hbranch⟩ := branchExponent f y
      obtain ⟨U,hU,hu⟩ := branchSlope hy hp I L H hl hh hh' hnt y
        (closedAbove f x hc y ((hs y).mp (ht (Finset.mem_insert_self _ _)))) e r he hr' happ
      refine ⟨U ⊓ V,⟨hU,hV⟩,?_⟩
      filter_upwards [hv,hu] with m hm hm'
      intro C hC w hw
      have h₁ := hm C hC.2 w hw
      have h₂ : δ*r*wsum C w y ≤ m*degree C L + F C := by
        rw [mul_assoc]
        refine (mul_le_mul_of_nonneg_left (hm' C hC.1 _ (hbranch C w hw)) hd.le).trans ?_
        rw [mul_add]
        exact add_le_add (mul_le_of_le_one_left
          (mul_nonneg (Nat.cast_nonneg _) (hl.2 C)) hd') (hb C)
      rw [Finset.sum_insert hyT,Finset.card_insert_of_notMem hyT,Nat.cast_add,
        Nat.cast_add,Nat.cast_one,mul_add,add_mul,one_mul]
      conv_rhs => rw [add_comm]
      exact add_le_add h₂ h₁
  obtain ⟨U,hU,h⟩ := main S le_rfl
  refine ⟨U,hU,?_⟩
  filter_upwards [h] with m hm
  intro C hC i hi
  obtain ⟨w,rfl,hw⟩ := hi
  have h' := hm C hC w (fun P t ht => by
    by_cases he : f (C.f P.val) = x
    · exact ((hw P).2 he).1 t ht
    rw [(hw P).1 he]
    simp)
  unfold wsum at h'
  rw [sumBranches f x S hs C w (fun P => (hw P).1)] at h'
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hne) : (0:ℝ) < S.card)).mp
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hrc (Nat.cast_nonneg _)).trans h'

end BCHM.BB

end
end
