module

public import BCHM.Session1.BoundedChart
public import BCHM.Session1.FrameRelations
public import BCHM.Session1.HilbertSections
public import BCHM.Session5.MatrixBasis
public import BCHM.Session5.MatrixChart
public import BCHM.Session5.MatrixStable
public import BCHM.Session5.MatrixTwists
import BCHM.Numerical
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.ChartClearing
import BCHM.Session1.JetLength
import BCHM.Session1.Linear
import BCHM.Session1.Restriction
import BCHM.Session2.Sections
import Mathlib.Algebra.Algebra.Operations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-! The graded modules on the standard affine opens in divisorial
coordinates. Clearing the powers of a homogeneous coordinate is
the usual pole-clearing argument at finitely many primes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open Session1 Bounded ProductChart Tile
variable {k : Type u} [Field k] {X : Variety k} {A B D : Divisor X}
attribute [local instance] Variety.scalars

def localSpace (hn : IsNormal X.S) (D : Divisor X) (U : X.S.Opens) : Submodule k X.F where
  carrier := {x | IsSection D U 1 x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    by_cases h : a+b = 0
    · exact Or.inl h
    rcases ha with rfl | ha
    · simpa using hb
    rcases hb with rfl | hb
    · rw [add_zero]; exact Or.inr ha
    refine Or.inr fun P hp => ?_
    have := primeStalkDVR hn P
    have hm := Scheme.ord_add (x := P.val) h
    have h1 := ha P hp
    have h2 := hb P hp
    unfold ord at *
    omega
  smul_mem' := by
    intro a t ht
    by_cases ha : a = 0
    · exact Or.inl (by simp [ha])
    by_cases h : t = 0
    · exact Or.inl (by simp [h])
    refine Or.inr fun P hp => ?_
    let g := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
    have hu := (isUnit_iff_ne_zero.mpr ha).map g.hom
    have he : Scheme.ord (algebraMap k X.F a) P.val = 0 :=
      Scheme.ord_of_isUnit hu (Opens.mem_top _)
    rw [Algebra.smul_def, ord, Scheme.ord_mul ((map_ne_zero (algebraMap k X.F)).mpr ha) h,
      he, zero_add]
    exact (show IsSection D U 1 t from ht).resolve_left h P hp

def twist (A B : Divisor X) (a : W) : Divisor X := a.1 • A + a.2 • B

@[simp] theorem twist_zero : twist A B 0 = 0 := by simp [twist]
@[simp] theorem twist_H : twist A B H = A := by simp [twist]
@[simp] theorem twist_step (n : ℕ) : twist A B (step n) = n • A := by simp [twist,step]
theorem twist_add (a b) : twist A B (a+b) = twist A B a + twist A B b := by
  simp [twist,add_zsmul,add_add_add_comm]
theorem twist_neg (a) : twist A B (-a) = -twist A B a := by simp [twist,neg_add_rev,add_comm]

theorem localMul {U : X.S.Opens} {s t : X.F} (hs : IsSection A U 1 s)
    (ht : IsSection B U 1 t) : IsSection (A+B) U 1 (s*t) := by
  by_cases h : s = 0
  · exact Or.inl (by rw [h,zero_mul])
  by_cases h' : t = 0
  · exact Or.inl (by rw [h',mul_zero])
  apply (unroundedSectionTest _ _ _ _ (mul_ne_zero h h')).mpr
  intro P hp
  have h₁ := (unroundedSectionTest _ _ _ _ h).mp hs P hp
  have h₂ := (unroundedSectionTest _ _ _ _ h').mp ht P hp
  rw [Finsupp.add_apply,ord,Scheme.ord_mul h h',Int.cast_add]
  unfold ord at *
  linarith

theorem atChart {s : X.F} {P : Prime X} (h : P.val ∈ chart A s) :
    (ord P s : ℝ) + A P = 0 := by
  obtain ⟨_,_,hy,e⟩ := h
  simpa using e P hy

theorem extendLocal {s t : X.F} (hs : s ≠ 0) (h : s ∈ complete A 1)
    (ht : IsSection D (chart A s) 1 t) :
    ∃ n : ℕ, s ^ n * t ∈ complete (n • A + D) 1 := by
  by_cases h0 : t = 0
  · exact ⟨0,Or.inl (by simp [h0])⟩
  obtain ⟨n,hn⟩ := clear_poles (V := chart A s) (W := ⊤) D A t s h0 hs
    (fun P hp => by simpa using (unroundedSectionTest _ _ _ _ h0).mp ht P hp)
    (fun _ hp => atChart hp) (fun P hp h' => by simpa using generator_boundary hs h P hp h')
  refine ⟨n,?_⟩
  rw [mul_comm,add_comm]
  exact (unroundedSectionTest _ _ _ _ (mul_ne_zero h0 (pow_ne_zero _ hs))).mpr
    fun P hp => by simpa using hn P hp

theorem localUnit {s : X.F} {U : X.S.Opens} (hs : s ≠ 0)
    (h : ∀ P : Prime X, P.val ∈ U → (ord P s : ℝ) + D P = 0) :
    IsSection D U 1 s ∧ IsSection (-D) U 1 s⁻¹ := by
  constructor
  · exact (unroundedSectionTest _ _ _ _ hs).mpr fun P hp => by simpa using (h P hp).ge
  · apply (unroundedSectionTest _ _ _ _ (inv_ne_zero hs)).mpr
    intro P hp
    have e := h P hp
    simp only [Finsupp.neg_apply,ord,Scheme.ord_inv,Int.cast_neg,Nat.cast_one,one_mul] at e ⊢
    linarith

def Paired (A B : Divisor X) (s : X.F) : Prop :=
  ∃ p ∈ complete (A+B) 1, ∃ q ∈ complete (A-B) 1, p*q = s*s

theorem frameLocal {s : X.F} (hs : s ≠ 0) (hp : Paired A B s) (a : W) :
    ∃ t : X.F, IsSection (twist A B a) (chart A s) 1 t ∧
      IsSection (twist A B (-a)) (chart A s) 1 t⁻¹ ∧ t ≠ 0 := by
  obtain ⟨p,hp,q,hq,he⟩ := hp
  obtain ⟨hp',hq'⟩ := mul_ne_zero_iff.mp (show p*q ≠ 0 by rw [he];exact mul_ne_zero hs hs)
  let f := p/s
  have hf := div_ne_zero hp' hs
  have ht := mul_ne_zero (zpow_ne_zero a.1 hs) (zpow_ne_zero a.2 hf)
  rw [twist_neg]
  suffices e : ∀ P : Prime X, P.val ∈ chart A s →
      (ord P (s ^ a.1 * f ^ a.2) : ℝ) + twist A B a P = 0 by
    exact ⟨_,(localUnit ht e).1,(localUnit ht e).2,ht⟩
  intro P hP
  have h₀ := atChart hP
  have h₁ := (unroundedSectionTest _ _ _ _ hp').mp hp P trivial
  have h₂ := (unroundedSectionTest _ _ _ _ hq').mp hq P trivial
  have h₃ := congrArg (fun x => (ord P x : ℝ)) he
  have h₄ : (ord P f : ℝ) + B P = 0 := by
    simp only [f,ord,Scheme.ord_mul hp' hq',Scheme.ord_mul hs hs,
      Scheme.ord_div _ hp' hs,Int.cast_add,Int.cast_sub,Finsupp.add_apply,Finsupp.sub_apply,
      Nat.cast_one,one_mul] at h₀ h₁ h₂ h₃ ⊢
    linarith
  rw [twist,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,zsmul_eq_mul,zsmul_eq_mul,
    ord,Scheme.ord_mul (zpow_ne_zero _ hs) (zpow_ne_zero _ hf),Scheme.ord_zpow,Scheme.ord_zpow]
  push_cast
  unfold ord at h₀ h₄
  rw [eq_neg_of_add_eq_zero_left h₀,eq_neg_of_add_eq_zero_left h₄]
  ring

end BCHM.NR.Matrices
end

/-! Homogenize regular functions on an embedded chart, and realize
the abstract two-weight frame by rational sections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open Session1 Bounded ProductChart Tile
variable {k : Type u} [Field k] {X : Variety k} {A B D : Divisor X}
attribute [local instance] Variety.scalars

theorem homogeneous {F : Type*} [Field F] [Algebra k F]
    {ι : Type*} {h : ι → F} {i : ι} (hi : h i ≠ 0) {x : F}
    (hx : x ∈ Algebra.adjoin k (Set.range fun l => h l / h i)) :
    ∃ n : ℕ, h i ^ n * x ∈ Submodule.span k (Set.range h) ^ n := by
  let S := Submodule.span k (Set.range h)
  have hm (l : ι) : h l ∈ S := Submodule.subset_span (Set.mem_range_self l)
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨l,rfl⟩ := hy
    exact ⟨1,by rw [pow_one,pow_one,mul_div_cancel₀ _ hi];exact hm _⟩
  | algebraMap c =>
    refine ⟨0,?_⟩
    rw [pow_zero,pow_zero,one_mul,Submodule.one_eq_span,Submodule.mem_span_singleton]
    exact ⟨c,by rw [Algebra.smul_def,mul_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm'⟩ := hy
    refine ⟨n+m,?_⟩
    rw [mul_add]
    apply Submodule.add_mem
    · rw [Nat.add_comm,pow_add,pow_add,mul_assoc]
      exact Submodule.mul_mem_mul (Submodule.pow_mem_pow S (hm i) _) hn
    · rw [pow_add,pow_add,mul_assoc]
      exact Submodule.mul_mem_mul (Submodule.pow_mem_pow S (hm i) _) hm'
  | mul x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    refine ⟨n+m,?_⟩
    rw [pow_add,pow_add,mul_mul_mul_comm]
    exact Submodule.mul_mem_mul hn hm

theorem localOrd {U : X.S.Opens} {x : X.F} (h : IsSection 0 U 1 x)
    (P : Prime X) (hp : P.val ∈ U) : 0 ≤ ord P x := by
  by_cases hx : x = 0
  · simp [hx,ord]
  simpa using (h.resolve_left hx) P hp

variable {n : ℕ} {s : Fin n → X.F}
theorem expand (hn : IsNormal X.S) (he : Embedding A s) (i : Fin n)
    {x : X.F} (hx : IsSection 0 (chart A (s i)) 1 x) :
    ∃ m : ℕ, s i ^ m * x ∈ Submodule.span k (Set.range s) ^ m := by
  obtain ⟨U,hU,_,hg,e⟩ := he.2.2.2 i
  apply homogeneous (he.2.1 i).1
  change x ∈ (↑(Algebra.adjoin k (Set.range fun l => s l / s i)) : Set X.F)
  rw [← e]
  exact (regularInCodimensionOne hn U x (fun P hp => localOrd hx P ((hg _).mp hp))).exists

theorem restrictSection {x : X.F} (hx : x ∈ complete D 1) (U : X.S.Opens) :
    IsSection D U 1 x := (show IsSection D ⊤ 1 x from hx).imp_right fun h P _ => h P trivial

def matrixFrame (hn : IsNormal X.S) (he : Embedding A s) (hp : ∀ i, Paired A B (s i)) :
    Tile.Frame k X.F (Fin n) where
  h := s
  ne := fun i => (he.2.1 i).1
  ring := fun a i => localSpace hn (twist A B a) (chart A (s i))
  one := by
    intro i
    rw [twist_zero]
    exact (unroundedSectionTest _ _ _ _ one_ne_zero).mpr fun P _ => by simp [ord]
  mul := by
    intro a b i x y hx hy
    rw [twist_add]
    exact localMul (A := twist A B a) (B := twist A B b) hx hy
  active := by
    intro i l
    rw [twist_H]
    exact restrictSection (he.2.1 l).2 _
  inverse := by
    intro i
    rw [twist_neg,twist_H]
    exact (localUnit (he.2.1 i).1 (fun _ h => atChart h)).2
  basis := fun a i => frameLocal (he.2.1 i).1 (hp i) a
  clears := by
    intro a l x hx i
    obtain ⟨m,hm⟩ := extendLocal (D := twist A B a) (he.2.1 l).1 (he.2.1 l).2 hx
    exact ⟨m,by rw [twist_add,twist_step]; exact restrictSection hm _⟩
  words := by
    intro i x hx
    rw [twist_zero] at hx
    exact expand hn he i hx

end BCHM.NR.Matrices
end

/-! A free system has a nonvanishing restriction to each nonempty
closed subscheme. Affineness turns the local generators into the
unit ideal on any chosen standard chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open Session1 Bounded ProductChart Tile
variable {k : Type u} [Field k] {X : Variety k} {A B D : Divisor X}
attribute [local instance] Variety.scalars
variable {n : ℕ} {s : Fin n → X.F}
variable (hn : IsNormal X.S) (he : Embedding A s) (hp : ∀ i, Paired A B (s i))

theorem fromGlobal {a : W} {t : X.F} (ht : t ∈ complete (twist A B a) 1)
    (J : Closed (matrixFrame hn he hp)) : (fun _ => t) ∈ J.sections a :=
  J.constant fun i => restrictSection ht (chart A (s i))

theorem toGlobal {a : W} {u : Fin n → X.F} (hu : u ∈ (matrixFrame hn he hp).base.sections a) :
    ∃ t ∈ complete (twist A B a) 1, u = fun _ => t := by
  obtain ⟨i,_⟩ := he.2.2.1 (genericPoint X.S)
  have h (l : Fin n) : u l = u i := by
    obtain ⟨m,hm⟩ := hu.2 i l
    change s l ^ m * (u l-u i) ∈ (⊥ : Submodule k X.F) at hm
    simp only [Submodule.mem_bot] at hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left
      (pow_ne_zero _ (he.2.1 l).1))
  refine ⟨u i,?_,funext h⟩
  by_cases h0 : u i = 0
  · exact Or.inl h0
  refine Or.inr fun P _ => ?_
  obtain ⟨l,hl⟩ := he.2.2.1 P.val
  have ht : IsSection (twist A B a) (chart A (s l)) 1 (u i) := by
    rw [← h l]
    exact hu.1 l
  exact ht.resolve_left h0 P hl

theorem equationOf {U : X.S.Opens} {f : X.F} (hf : f ≠ 0) (hs : IsSection D U 1 f)
    (ht : IsSection (-D) U 1 f⁻¹) {x : X.S} (hx : x ∈ U) : LocalEquation D x f⁻¹ := by
  refine ⟨U,hx,inv_ne_zero hf,fun P hP => ?_⟩
  have h₁ := (unroundedSectionTest _ _ _ _ hf).mp hs P hP
  have h₂ := (unroundedSectionTest _ _ _ _ (inv_ne_zero hf)).mp ht P hP
  simp only [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.neg_apply,Nat.cast_one,one_mul] at h₁ h₂ ⊢
  linarith

theorem freeRestrict (J : Closed (matrixFrame hn he hp)) (i : Fin n)
    (hi : 1 ∉ J.part 0 i) {a : W} (h : Free (twist A B a)) : J.Has a := by
  let M := matrixFrame hn he hp
  obtain ⟨U,hU,ha,hg,hr⟩ := he.2.2.2 i
  have heq : U = chart A (s i) := Opens.ext (Set.ext hg)
  have hreg (r : Γ(X.S,U)) : X.S.germToFunctionField U r ∈ M.ring 0 i := by
    change X.S.germToFunctionField U r ∈ M.algebra i
    rw [M.algebra_eq]
    exact (show X.S.germToFunctionField U r ∈
      (↑(Algebra.adjoin k (Set.range fun l => s l / s i)) : Set X.F) by
      rw [← hr]; exact ⟨r,rfl⟩)
  let I : Ideal Γ(X.S,U) := {
    carrier := {r | X.S.germToFunctionField U r ∈ J.part 0 i}
    zero_mem' := by simp
    add_mem' := by
      intro r t hr ht
      change X.S.germToFunctionField U (r+t) ∈ J.part 0 i
      rw [map_add]
      exact Submodule.add_mem _ hr ht
    smul_mem' := by
      intro r t ht
      change X.S.germToFunctionField U (r*t) ∈ J.part 0 i
      rw [map_mul]
      simpa using J.mul (hreg r) (show X.S.germToFunctionField U t ∈ J.part 0 i from ht) }
  obtain ⟨f,hf,hf',hf0⟩ := M.basis a i
  have hff : IsSection (twist A B a) U 1 f := by rw [heq];exact hf
  have hff' : IsSection (-twist A B a) U 1 f⁻¹ := by rw [heq,← twist_neg];exact hf'
  by_contra he'
  have ht : I = ⊤ := by
    rw [← Ideal.span_eq I]
    apply ha.self_le_iSup_basicOpen_iff.mp
    intro x hx
    obtain ⟨t,ht,hx'⟩ := h.2 x
    have hm : (fun _ => t) ∈ J.zero a := by
      by_contra hm
      exact he' ⟨_,fromGlobal hn he hp ht J,hm⟩
    have hmem : f⁻¹*t ∈ J.part 0 i := by
      simpa using J.mul hf' (J.zero_iff.mp hm i)
    have hsec : IsSection 0 U 1 (f⁻¹*t) := by
      simpa using localMul hff' (restrictSection ht U)
    obtain ⟨r,hr,_⟩ := regularInCodimensionOne hn U _ (localOrd hsec)
    have hI : r ∈ I := by change X.S.germToFunctionField U r ∈ J.part 0 i;rwa [hr]
    refine Opens.mem_iSup.mpr ⟨⟨r,hI⟩,(X.S.mem_basicOpen r x hx).mpr ?_⟩
    have ht' : LocalEquation (twist A B a) x t⁻¹ := by
      obtain ⟨ht,V,hV,h⟩ := hx'
      refine ⟨V,hV,inv_ne_zero ht,fun P hp => ?_⟩
      have hP := h P hp
      simp only [ord,Scheme.ord_inv,Int.cast_neg,Nat.cast_one,one_mul] at hP ⊢
      linarith
    obtain ⟨z,hz,hzz⟩ := ratio_unit hn (equationOf hf0 hff hff' hx) ht'
    convert hz using 1
    apply IsFractionRing.injective _ X.S.functionField
    rw [X.S.algebraMap_germ_eq_germToFunctionField,hr,hzz,div_inv_eq_mul]
  apply hi
  have hI : 1 ∈ I := (Ideal.eq_top_iff_one I).mp ht
  change X.S.germToFunctionField U 1 ∈ J.part 0 i at hI
  rwa [map_one] at hI

theorem numerics (h : ∀ j : ℤ, ∃ e : ℕ, 0 < e ∧ Free (twist A B (e,-2 * e * j))) :
    Numerics (matrixFrame hn he hp) := by
  constructor
  · intro i
    obtain ⟨p,hp',q,hq,e⟩ := hp i
    refine ⟨fun _ => p,fun _ => q,fromGlobal hn he hp ?_ _,fromGlobal hn he hp ?_ _,funext fun _ => e⟩
    · simpa [twist] using hp'
    · simpa [twist,sub_eq_add_neg] using hq
  · intro J i hi j
    obtain ⟨e,he',hf⟩ := h j
    refine ⟨e,he',?_⟩
    obtain ⟨l,hl⟩ := not_forall.mp (mt J.zero_iff.mpr hi)
    apply freeRestrict hn he hp J l _ hf
    intro h1
    exact hl (by simpa [Tile.Frame.X] using J.mul ((matrixFrame hn he hp).active l i) h1)

end BCHM.NR.Matrices
end

/-! Uniform generation. Each single twist is generated far up its
column. Surjectivity of multiplication by the homogeneous coordinates
descends generation down to a level independent of the twist. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open Session1 Bounded Tile
variable {k : Type u} [Field k] {X : Variety k} {A B D : Divisor X}
attribute [local instance] Variety.scalars
variable {n : ℕ} {s : Fin n → X.F}
variable (hn : IsNormal X.S) (he : Embedding A s) (hp : ∀ i, Paired A B (s i))

theorem freeOfEmbedding (he : Embedding A s) : Free A :=
  ⟨he.1,fun x => by
    obtain ⟨i,hi⟩ := he.2.2.1 x
    exact ⟨_,(he.2.1 i).2,hi⟩⟩

theorem freeDown {a : W} (ha : Cartier (twist A B a))
    (hg : (matrixFrame hn he hp).base.Generates a)
    (h : Free (twist A B (H+a))) : Free (twist A B a) := by
  refine ⟨ha,fun x => ?_⟩
  obtain ⟨t,ht,hg'⟩ := h.2 x
  obtain ⟨v,hv,e⟩ := hg _ (fromGlobal hn he hp ht _)
  choose f hf ef using fun i => toGlobal hn he hp (hv i)
  obtain ⟨i,_⟩ := he.2.2.1 x
  have he' : (∑ l, s l*f l) = t := by
    have hu := (matrixFrame hn he hp).base.zero_iff.mp e i
    change _ - _ ∈ (⊥ : Submodule k X.F) at hu
    simp only [Submodule.mem_bot] at hu
    have hu' := sub_eq_zero.mp hu
    symm
    convert hu' using 1
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [ef];rfl
  rw [twist_add,twist_H] at hg'
  obtain ⟨l,hl⟩ := generator hn hg' (fun l => s l*f l)
    (fun l => multiply (he.2.1 l).2 (hf l)) (fun _ => 1) (by simpa using he')
  exact ⟨f l,hf l,((ProductChart.gen_mul (he.2.1 l).1 (mul_ne_zero_iff.mp hl.1).2
    (he.2.1 l).2 (hf l) x).mp hl).2⟩

theorem uniformFree [IsAlgClosed k] (hb : Cartier B)
    (hw : Numerics (matrixFrame hn he hp)) :
    ∃ m : ℕ, 0 < m ∧ ∀ j : ℤ, Free (m • A + j • B) := by
  obtain ⟨N,hN⟩ := (Tile.Frame.stable hw (matrixFrame hn he hp).base).eventual
  let m := N.toNat + 1
  refine ⟨m,Nat.succ_pos _,fun j => ?_⟩
  have down (r : ℕ) (hr : m ≤ r) (h : Free ((r+1) • A + j • B)) :
      Free (r • A + j • B) := by
    have h₀ : twist A B (r,j) = r • A + j • B := by simp [twist]
    have h₁ : twist A B (H+((r:ℤ),j)) = (r+1) • A + j • B := by
      rw [twist_add,twist_H,h₀,succ_nsmul]
      abel
    rw [← h₀]
    have hcart : Cartier (twist A B (r,j)) := by
      rw [h₀]
      exact cartier_add (Comparison.cartierNat he.1 r) (Comparison.cartierInt hb j)
    exact freeDown hn he hp hcart (hN (r,j) (show N ≤ (r:ℤ) by unfold m at hr;omega)).2.1
      (by rw [h₁];exact h)
  obtain ⟨d,hd,_,v,hv,_⟩ := ((eventually_ge_atTop m).and
    (GrowthBound.eventuallyEmbedded hn he (Comparison.cartierInt hb j))).exists
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hd
  have descend (q : ℕ) : Free ((m+q) • A + j • B) → Free (m • A + j • B) := by
    induction q with
    | zero => exact id
    | succ q ih => exact fun h => ih (down _ (Nat.le_add_right m q) h)
  exact descend q (freeOfEmbedding hv)

end BCHM.NR.Matrices
end

/-! Segre coordinates adapted to the second line bundle. The squares
of the new coordinates are products of sections of the two nearby
twists, which makes both twists trivial on each chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open Session1 Bounded Tile
variable {k : Type u} [Field k] {X : Variety k} {A B D : Divisor X}
attribute [local instance] Variety.scalars

theorem productPair (hn : IsNormal X.S) {n : ℕ} {s : Fin n → X.F}
    (he : Embedding A s) (hp : Free (A+B)) (hq : Free (A+ -B)) :
    CanEmbed {x | Paired (A+((A+B)+(A+ -B))) B x} (A+((A+B)+(A+ -B))) := by
  let T := {x : X.F | ∃ p ∈ complete (A+B) 1, ∃ q ∈ complete (A+ -B) 1, x = p*q}
  apply ProductChart.product (T := T) hn he (cartier_add he.1 (cartier_add hp.1 hq.1))
  · rintro _ ⟨_,hp,_,hq,rfl⟩
    exact multiply hp hq
  · intro x
    obtain ⟨p,hp,g⟩ := hp.2 x
    obtain ⟨q,hq,f⟩ := hq.2 x
    exact ⟨p*q,⟨_,hp,_,hq,rfl⟩,(ProductChart.gen_mul g.1 f.1 hp hq x).mpr ⟨g,f⟩⟩
  · rintro i _ ⟨p,hp,q,hq,rfl⟩
    have h := (he.2.1 i).2
    refine ⟨p*p*q,?_,s i*s i*q,?_,by ring⟩
    · convert multiply (multiply hp hp) hq using 2
      abel
    · convert multiply (multiply h h) hq using 2
      abel

theorem pairing (hn : IsNormal X.S) {n : ℕ} {s : Fin n → X.F}
    (he : Embedding A s) (hb : Cartier B) :
    ∃ r : ℕ, 0 < r ∧ ∃ m : ℕ, ∃ v : Fin m → X.F, Embedding (r • A) v ∧
      ∀ i, Paired (r • A) B (v i) := by
  have h₀ : Cartier (0 : Divisor X) := by
    simpa using cartier_add hb (cartier_neg hb)
  obtain ⟨a,ha,⟨_,v,hv,_⟩,⟨_,p,hp,_⟩,⟨_,q,hq,_⟩⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((GrowthBound.eventuallyEmbedded hn he h₀).and ((GrowthBound.eventuallyEmbedded hn he hb).and
    (GrowthBound.eventuallyEmbedded hn he (cartier_neg hb))))).exists
  rw [add_zero] at hv
  have e := productPair hn hv (freeOfEmbedding hp) (freeOfEmbedding hq)
  rw [show a • A + ((a • A+B)+(a • A+ -B)) = (a+(a+a)) • A by
    rw [add_nsmul,add_nsmul];abel] at e
  obtain ⟨m,t,ht,g⟩ := e
  exact ⟨a+(a+a),by omega,m,t,ht,fun i => g (Set.mem_range_self i)⟩

end BCHM.NR.Matrices
end

/-! Numerically trivial Cartier twists. Amplitude of each individual
opposite twist supplies the numerical hypothesis of chart induction.
All subsequent generation bounds hold simultaneously for every power. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open NV Session1 Bounded Dimension.CurveTheory
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {A B : Divisor X}
attribute [local instance] Variety.scalars

theorem oppositeFree (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hh : VeryAmple A) (hc : Cartier B) (hz : AbsTrivial B) (j : ℤ) :
    ∃ e : ℕ, 0 < e ∧ Free (twist A B (e,-2 * e * j)) := by
  let c := -2*j
  have hπ : ProjectiveOver (U := point k) X.toSpec := ⟨hp,Category.comp_id _⟩
  have hi : IsIso (point k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  have hd := Comparison.cartierInt hc c
  have hnef : Nef (U := point k) X.toSpec (c • B) := by
    apply (nefCurveCriterion _ hπ hn _ (realCartier hd)).mpr
    intro C _
    rw [← Int.cast_smul_eq_zsmul ℝ,degree_smul hn C hz.1,hz.2,mul_zero]
  have ha : Ample (U := point k) X.toSpec (A + c • B) := by
    rw [add_comm]
    simpa using hnef.2 _ (ampleOfCartier (amplePoint hh)) 1 one_pos
  have hD := cartier_add hh.1 hd
  obtain ⟨e,he,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (eventual_frames hn hi hD ha)).exists
  have eq : twist A B (e,-2 * e * j) = e • (A+c • B) := by
    change (e:ℤ) • A + ((-2*(e:ℤ)*j) • B) = _
    rw [show -2*(e:ℤ)*j = (e:ℤ)*c by unfold c;ring,mul_smul,← zsmul_add,natCast_zsmul]
  refine ⟨e,he,?_⟩
  rw [eq]
  refine ⟨Comparison.cartierNat hD e,fun x => ?_⟩
  obtain ⟨t,ht,hg⟩ := h x trivial
  exact ⟨t,by simpa only [IsSection,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] using ht,
    by simpa only [GeneratesAt,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul] using hg⟩

theorem common (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hh : VeryAmple A) (hc : Cartier B) (hz : AbsTrivial B) :
    ∃ m : ℕ, 0 < m ∧ ∀ j : ℤ, Free (m • A + j • B) := by
  obtain ⟨hA,n,s,hs,hg,he⟩ := hh
  obtain ⟨r,hr,d,v,hv,hf⟩ := pairing hn (A := A) (s := s) ⟨hA,hs,hg,he⟩ hc
  have hh' : VeryAmple (r • A) := ⟨hv.1,d,v,hv.2⟩
  obtain ⟨b,hb,hu⟩ := uniformFree hn hv hf hc
    (numerics hn hv hf (oppositeFree hn hp hh' hc hz))
  exact ⟨b*r,Nat.mul_pos hb hr,fun j => by rw [mul_smul]; exact hu j⟩

theorem bounded (hn : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hh : VeryAmple A) (hc : Cartier B) (hz : AbsTrivial B) :
    ∃ m : ℕ, 0 < m ∧
      let D := m • A + m • A
      ∀ j : ℕ, ∃ M : Fin (hZero D) → Fin (hZero D) → X.F,
        RankOneMatrix D M ∧ Factors M (m • A + j • B) (m • A - j • B) := by
  obtain ⟨m,hm,h⟩ := common hn hp hh hc hz
  refine ⟨m,hm,fun j => ?_⟩
  have h₁ : Free (m • A + j • B) := by simpa using h j
  have h₂ : Free (m • A - j • B) := by simpa [sub_eq_add_neg] using h (-(j:ℤ))
  apply matrix hn h₁ h₂ (by abel)
  obtain ⟨hA,n,s,hs,hg,he⟩ := hh
  exact GrowthBound.finite_all hn hp (H := A) (s := s) ⟨hA,hs,hg,he⟩ _

end BCHM.NR.Matrices
end
