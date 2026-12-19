module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Data.Int.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-! Twisted chart sections of the two line bundles. A weight (m,j)
stands for mH+jL. On an overlap with the chart hₗ ≠ 0 we can work
in the first chart after multiplication by a sufficiently high power
of hₗ. We use this description also for ideals of closed subschemes. -/
@[expose] public noncomputable section
open scoped Classical
universe u v w
namespace BCHM.NR.Tile
abbrev W := ℤ × ℤ
abbrev H : W := (1,0)
abbrev L : W := (0,1)
def step (n : ℕ) : W := (n,0)
@[simp] lemma step_zero : step 0 = 0 := by ext <;> simp [step]
lemma step_add (m n : ℕ) : step (m+n) = step m + step n := by ext <;> simp [step]
@[simp] lemma step_one : step 1 = H := by ext <;> simp [step]

variable {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Field F] [Algebra k F]

/-- The chart modules lie in a common field of rational functions. -/
structure Frame (k : Type u) (F : Type v) (ι : Type w)
    [Field k] [Field F] [Algebra k F] where
  h : ι → F
  ne : ∀ i, h i ≠ 0
  ring : W → ι → Submodule k F
  one : ∀ i, 1 ∈ ring 0 i
  mul : ∀ {a b i x y}, x ∈ ring a i → y ∈ ring b i → x*y ∈ ring (a+b) i
  active : ∀ i l, h l ∈ ring H i
  inverse : ∀ i, (h i)⁻¹ ∈ ring (-H) i
  basis : ∀ a i, ∃ x : F, x ∈ ring a i ∧ x⁻¹ ∈ ring (-a) i ∧ x ≠ 0
  clears : ∀ {a l x}, x ∈ ring a l → ∀ i, ∃ n, h l ^ n * x ∈ ring (step n+a) i
  words : ∀ {i x}, x ∈ ring 0 i →
    ∃ n : ℕ, h i ^ n * x ∈ Submodule.span k (Set.range h) ^ n

structure Closed (M : Frame k F ι) where
  part : W → ι → Submodule k F
  sub : ∀ a i, part a i ≤ M.ring a i
  mul : ∀ {a b i x y}, x ∈ M.ring a i → y ∈ part b i → x*y ∈ part (a+b) i
  clears : ∀ {a l x}, x ∈ part a l → ∀ i, ∃ n, M.h l ^ n * x ∈ part (step n+a) i

namespace Frame
variable (M : Frame k F ι)

def base : Closed M := ⟨fun _ _ => ⊥,fun _ _ => bot_le,by simp_all,by
  intro a l x h i
  exact ⟨0,by simpa using h⟩⟩

def full : Closed M := ⟨M.ring,fun _ _ => le_rfl,M.mul,M.clears⟩

lemma powers (i l : ι) (n : ℕ) : M.h l ^ n ∈ M.ring (step n) i := by
  induction n with
  | zero => simpa using M.one i
  | succ n ih =>
    rw [pow_succ,step_add,step_one]
    exact M.mul ih (M.active i l)

lemma units (i : ι) (n : ℕ) : (M.h i ^ n)⁻¹ ∈ M.ring (-step n) i := by
  induction n with
  | zero => simpa using M.one i
  | succ n ih =>
    rw [pow_succ,mul_inv_rev,step_add,step_one,neg_add_rev]
    exact M.mul (M.inverse i) ih

end Frame

namespace Closed
variable {M : Frame k F ι} {a b : W} {i l : ι} {x y : F}
variable (J : Closed M)

lemma raise {m : ℕ} (h : M.h l ^ m * x ∈ J.part (step m+a) i) (n : ℕ) (hn : m ≤ n) :
    M.h l ^ n * x ∈ J.part (step n+a) i := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm,pow_add,mul_assoc,step_add,add_assoc]
  exact J.mul (M.powers _ _ _) h

lemma cancel (n : ℕ) (h : M.h i ^ n * x ∈ J.part (step n+a) i) : x ∈ J.part a i := by
  have e := J.mul (M.units i n) h
  rwa [neg_add_cancel_left,inv_mul_cancel_left₀ (pow_ne_zero _ (M.ne i))] at e

def overlap (i l : ι) (a : W) : Submodule k F where
  carrier := {x | ∃ n : ℕ, M.h l ^ n * x ∈ J.part (step n+a) i}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,h⟩ ⟨m,g⟩
    refine ⟨n+m,?_⟩
    rw [mul_add]
    exact Submodule.add_mem _ (J.raise h _ (Nat.le_add_right _ _))
      (J.raise g _ (Nat.le_add_left _ _))
  smul_mem' := by
    rintro r x ⟨n,h⟩
    exact ⟨n,by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h⟩

lemma own (h : x ∈ J.part a i) (l : ι) : x ∈ J.overlap i l a :=
  ⟨0,by simpa using h⟩

lemma other (h : x ∈ J.part a l) (i : ι) : x ∈ J.overlap i l a := J.clears h i

lemma onMul (h : x ∈ M.full.overlap i l a) (g : y ∈ J.overlap i l b) :
    x*y ∈ J.overlap i l (a+b) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  refine ⟨n+m,?_⟩
  rw [pow_add,mul_mul_mul_comm,step_add,add_add_add_comm]
  exact J.mul hn hm

lemma onSub (h : x - y ∈ J.overlap i l a) : y - x ∈ J.overlap i l a := by
  rw [← neg_sub]
  exact Submodule.neg_mem _ h

/-- Local representatives agreeing modulo the ideal on pairwise intersections. -/
def sections (a : W) : Submodule k (ι → F) where
  carrier := {u | (∀ i, u i ∈ M.ring a i) ∧ ∀ i l, u l - u i ∈ J.overlap i l a}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu,h⟩ ⟨hv,g⟩
    refine ⟨fun i => Submodule.add_mem _ (hu i) (hv i),fun i l => ?_⟩
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    exact Submodule.add_mem _ (h i l) (g i l)
  smul_mem' := by
    rintro r u ⟨hu,h⟩
    refine ⟨fun i => Submodule.smul_mem _ _ (hu i),fun i l => ?_⟩
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub]
    exact Submodule.smul_mem _ _ (h i l)

def zero (a : W) : Submodule k (ι → F) := Submodule.pi Set.univ (J.part a)

variable {u v : ι → F}

lemma zero_iff : u ∈ J.zero a ↔ ∀ i, u i ∈ J.part a i := by simp [zero]

lemma zero_le (a) : J.zero a ≤ J.sections a := by
  intro u h
  have e := (J.zero_iff).mp h
  exact ⟨fun i => J.sub _ _ (e i),fun i l =>
    Submodule.sub_mem _ (J.other (e l) i) (J.own (e i) l)⟩

lemma constant (h : ∀ i, x ∈ M.ring a i) : (fun _ => x) ∈ J.sections a :=
  ⟨h,fun _ _ => by simp⟩

lemma coord (l) : (fun _ => M.h l) ∈ J.sections H := J.constant fun i => M.active i l

lemma sectionMul (h : u ∈ J.sections a) (g : v ∈ J.sections b) :
    u*v ∈ J.sections (a+b) := by
  refine ⟨fun i => M.mul (h.1 i) (g.1 i),fun i l => ?_⟩
  have h₁ := J.onMul (M.full.other (h.1 l) i) (g.2 i l)
  have h₂ := J.onMul (M.full.own (g.1 i) l) (h.2 i l)
  rw [add_comm b] at h₂
  rw [Pi.mul_apply,Pi.mul_apply,show u l * v l - u i * v i =
    u l * (v l - v i) + v i * (u l - u i) by ring]
  exact Submodule.add_mem _ h₁ h₂

lemma zeroMul (h : u ∈ J.sections a) (g : v ∈ J.zero b) : u*v ∈ J.zero (a+b) :=
  J.zero_iff.mpr fun i => J.mul (h.1 i) (J.zero_iff.mp g i)

end Closed
end BCHM.NR.Tile
end

/-! Noetherian induction is available for closed chart ideals. A
degree-zero component on each standard affine open determines all
the twisted components by the local frames. -/
@[expose] public noncomputable section
open scoped Classical
universe u v w
namespace BCHM.NR.Tile
variable {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Field F] [Algebra k F]

namespace Frame
variable (M : Frame k F ι)

def algebra (i : ι) : Subalgebra k F :=
  (M.ring 0 i).toSubalgebra (M.one i) (fun _ _ hx hy => by simpa using M.mul hx hy)

lemma algebra_eq (i) : M.algebra i = Algebra.adjoin k (Set.range fun l => M.h l / M.h i) := by
  let A := Algebra.adjoin k (Set.range fun l => M.h l / M.h i)
  have hp (n : ℕ) (y : F) (hy : y ∈ Submodule.span k (Set.range M.h) ^ n) :
      y / M.h i ^ n ∈ A := by
    have hl (z : F) (hz : z ∈ Submodule.span k (Set.range M.h)) : z / M.h i ∈ A := by
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨l,rfl⟩ := hz; exact Algebra.subset_adjoin (Set.mem_range_self _)
      | zero => simp
      | add _ _ _ _ h g => rw [add_div]; exact A.add_mem h g
      | smul _ _ _ h => rw [smul_div_assoc]; exact A.toSubmodule.smul_mem _ h
    induction n generalizing y with
    | zero =>
      rw [pow_zero,Submodule.one_eq_span,Submodule.mem_span_singleton] at hy
      obtain ⟨c,rfl⟩ := hy
      simp [Algebra.smul_def]
    | succ n ih =>
      rw [pow_succ] at hy
      refine Submodule.mul_induction_on hy (fun x hx y hy => ?_) (fun _ _ h g => ?_)
      ·
        rw [pow_succ,← div_mul_div_comm]
        exact A.mul_mem (ih _ hx) (hl _ hy)
      · rw [add_div]; exact A.add_mem h g
  apply le_antisymm
  · intro x hx
    obtain ⟨n,hn⟩ := M.words (i := i) (x := x) hx
    simpa [pow_ne_zero n (M.ne i)] using hp n _ hn
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨l,rfl⟩
    change M.h l / M.h i ∈ M.ring 0 i
    simpa only [div_eq_mul_inv,add_neg_cancel] using M.mul (M.active i l) (M.inverse i)

instance [Finite ι] (i : ι) : Algebra.FiniteType k (M.algebra i) := by
  rw [M.algebra_eq]
  exact Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

end Frame

namespace Closed
variable {M : Frame k F ι}

def affine (J : Closed M) (i : ι) : Ideal (M.algebra i) where
  carrier := {z | z.val ∈ J.part 0 i}
  zero_mem' := (J.part 0 i).zero_mem
  add_mem' hx hy := (J.part 0 i).add_mem hx hy
  smul_mem' := by
    intro r y hy
    change r.val * y.val ∈ J.part 0 i
    simpa using J.mul (a := 0) (b := 0) (i := i) (x := r.val) (y := y.val) r.property hy

lemma affine_le {J K : Closed M} : J.affine ≤ K.affine ↔ ∀ a i, J.part a i ≤ K.part a i := by
  refine ⟨fun h a i x hx => ?_,fun h i x hx => h 0 i hx⟩
  obtain ⟨t,ht,ht',ht0⟩ := M.basis a i
  have hu : t⁻¹ * x ∈ J.part 0 i := by simpa using J.mul ht' hx
  have hv : t⁻¹ * x ∈ K.part 0 i := h i (show (⟨_,J.sub 0 i hu⟩ : M.algebra i) ∈ J.affine i from hu)
  simpa [ht0] using K.mul ht hv

theorem induction [Fintype ι] (P : Closed M → Prop)
    (h : ∀ J : Closed M, (∀ K : Closed M, J.affine < K.affine → P K) → P J) (J : Closed M) :
    P J := by
  have ht : WellFoundedGT (∀ i, Ideal (M.algebra i)) := by
    apply wellFoundedGT_iff_monotone_chain_condition.mpr
    intro f
    have (i : ι) : IsNoetherianRing (M.algebra i) := Algebra.FiniteType.isNoetherianRing k _
    choose n hn using fun i => WellFoundedGT.monotone_chain_condition
      (show ℕ →o Ideal (M.algebra i) from ⟨fun r => f r i,fun _ _ h => f.monotone h i⟩)
    refine ⟨Finset.univ.sup n,fun m hm => funext fun i => ?_⟩
    have hi := Finset.le_sup (f := n) (Finset.mem_univ i)
    exact (hn i _ hi).symm.trans (hn i _ (hi.trans hm))
  have hw : WellFounded (fun K J : Closed M => K.affine > J.affine) :=
    InvImage.wf affine wellFounded_gt
  exact hw.induction J h

end Closed
end BCHM.NR.Tile
end

/-! The ideal quotient and sum for multiplication by a section, with
exactness on global sections at the first two terms. -/
@[expose] public noncomputable section
open scoped Classical
universe u v w
namespace BCHM.NR.Tile.Closed
variable {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Field F] [Algebra k F]
variable {M : Frame k F ι} {J : Closed M} {a b : W} {i l : ι} {x : F}
    {f v u : ι → F}

lemma sumOn (hf : f ∈ J.sections a) (hx : x ∈ M.full.overlap i l b)
    (g : f l*x ∈ J.overlap i l (a+b)) : f i*x ∈ J.overlap i l (a+b) := by
  have h := J.onMul hx (hf.2 i l)
  rw [add_comm b,mul_comm,sub_mul] at h
  simpa using Submodule.sub_mem _ g h

def kernel (hf : f ∈ J.sections a) : Closed M where
  part b i := {
    carrier := {x | x ∈ M.ring b i ∧ f i * x ∈ J.part (a+b) i}
    zero_mem' := by simp
    add_mem' := by
      rintro x y ⟨hx,h⟩ ⟨hy,g⟩
      exact ⟨Submodule.add_mem _ hx hy,by rw [mul_add]; exact Submodule.add_mem _ h g⟩
    smul_mem' := by
      rintro r x ⟨hx,h⟩
      exact ⟨Submodule.smul_mem _ _ hx,by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h⟩ }
  sub _ _ _ h := h.1
  mul := by
    rintro d b i x y hx ⟨hy,g⟩
    exact ⟨M.mul hx hy,by rw [add_left_comm,mul_left_comm]; exact J.mul hx g⟩
  clears := by
    rintro b l x ⟨hx,h⟩ i
    have g : f i*x ∈ J.overlap i l (a+b) :=
      sumOn hf (M.full.other (a := b) (l := l) hx i) (J.other h _)
    obtain ⟨m,hm⟩ := g
    obtain ⟨n,hn⟩ := M.clears hx i
    refine ⟨n+m,M.full.raise hn _ (Nat.le_add_right _ _),?_⟩
    rw [mul_left_comm,add_left_comm]
    exact J.raise hm _ (Nat.le_add_left _ _)

lemma kernelOn (hf : f ∈ J.sections a) (h : x ∈ M.full.overlap i l b) :
    x ∈ (kernel hf).overlap i l b ↔ f i*x ∈ J.overlap i l (a+b) := by
  constructor
  · rintro ⟨n,_,hn⟩
    rw [mul_left_comm,add_left_comm] at hn
    exact ⟨n,hn⟩
  · rintro ⟨m,hm⟩
    obtain ⟨n,hn⟩ := h
    refine ⟨n+m,M.full.raise hn _ (Nat.le_add_right _ _),?_⟩
    rw [mul_left_comm,add_left_comm]
    exact J.raise hm _ (Nat.le_add_left _ _)

lemma toKernel (hf : f ∈ J.sections a) (b i) : J.part b i ≤ (kernel hf).part b i :=
  fun _ h => ⟨J.sub _ _ h,J.mul (hf.1 i) h⟩

lemma multiply (hf : f ∈ J.sections a) (h : u ∈ (kernel hf).sections b) :
    f*u ∈ J.sections (a+b) := by
  refine ⟨fun i => M.mul (hf.1 i) (h.1 i),fun i l => ?_⟩
  have h₁ := J.onMul (M.full.other (a := b) (l := l) (h.1 l) i) (hf.2 i l)
  have h₂ := (kernelOn hf (Submodule.sub_mem _
    (M.full.other (a := b) (l := l) (h.1 l) i)
    (M.full.own (a := b) (i := i) (h.1 i) l))).mp (h.2 i l)
  rw [add_comm b] at h₁
  rw [Pi.mul_apply,Pi.mul_apply,show f l * u l - f i * u i =
    u l * (f l - f i) + f i * (u l - u i) by ring]
  exact Submodule.add_mem _ h₁ h₂

lemma kernelZero (hf : f ∈ J.sections a) (h : u ∈ (kernel hf).sections b) :
    f*u ∈ J.zero (a+b) ↔ u ∈ (kernel hf).zero b := by
  rw [J.zero_iff,(kernel hf).zero_iff]
  exact ⟨fun g i => ⟨h.1 i,g i⟩,fun g i => (g i).2⟩

def cut (hf : f ∈ J.sections a) : Closed M where
  part b i := {
    carrier := {x | ∃ y ∈ M.ring (b-a) i, x - f i*y ∈ J.part b i}
    zero_mem' := ⟨0,by simp,by simp⟩
    add_mem' := by
      rintro x y ⟨p,hp,h⟩ ⟨q,hq,g⟩
      refine ⟨p+q,Submodule.add_mem _ hp hq,?_⟩
      rw [mul_add,add_sub_add_comm]
      exact Submodule.add_mem _ h g
    smul_mem' := by
      rintro r x ⟨y,hy,h⟩
      exact ⟨r • y,Submodule.smul_mem _ _ hy,by rw [mul_smul_comm,← smul_sub]; exact Submodule.smul_mem _ _ h⟩ }
  sub := by
    rintro b i x ⟨y,hy,h⟩
    have e := M.mul (hf.1 i) hy
    rw [add_sub_cancel] at e
    simpa using Submodule.add_mem _ (J.sub _ _ h) e
  mul := by
    rintro d b i x y hx ⟨z,hz,g⟩
    refine ⟨x*z,by rw [add_sub_assoc]; exact M.mul hx hz,?_⟩
    rw [mul_left_comm (f i),← mul_sub]
    exact J.mul hx g
  clears := by
    rintro b l x ⟨y,hy,h⟩ i
    have g := J.onMul (M.full.other (l := l) (a := b-a) hy i) (hf.2 i l)
    rw [sub_add_cancel,mul_comm,sub_mul] at g
    have hg := Submodule.add_mem _ (J.other h i) g
    rw [sub_add_sub_cancel] at hg
    obtain ⟨m,hm⟩ := hg
    obtain ⟨n,hn⟩ := M.clears hy i
    refine ⟨n+m,M.h l ^ (n+m) * y,?_,?_⟩
    · rw [add_sub_assoc]
      exact M.full.raise hn _ (Nat.le_add_right _ _)
    · rw [mul_left_comm (f i),← mul_sub]
      exact J.raise hm _ (Nat.le_add_left _ _)

lemma toCut (hf : f ∈ J.sections a) (b i) : J.part b i ≤ (cut hf).part b i :=
  fun _ h => ⟨0,Submodule.zero_mem _,by simpa using h⟩

lemma sectionLE {K : Closed M} (h : ∀ b i, J.part b i ≤ K.part b i) :
    J.sections b ≤ K.sections b := by
  intro u hu
  refine ⟨hu.1,fun i l => ?_⟩
  obtain ⟨n,hn⟩ := hu.2 i l
  exact ⟨n,h _ _ hn⟩

lemma zeroLE {K : Closed M} (h : ∀ b i, J.part b i ≤ K.part b i) : J.zero b ≤ K.zero b :=
  fun _ hu => K.zero_iff.mpr fun i => h _ _ (J.zero_iff.mp hu i)

lemma cutMul (hf : f ∈ J.sections a) (h : u ∈ (kernel hf).sections b) :
    f*u ∈ (cut hf).zero (a+b) := by
  apply (cut hf).zero_iff.mpr
  intro i
  exact ⟨u i,by rw [add_sub_cancel_left]; exact h.1 i,by simp⟩

lemma factor (hf : f ∈ J.sections a) (h : u ∈ J.sections (a+b))
    (g : u ∈ (cut hf).zero (a+b)) :
    ∃ v ∈ (kernel hf).sections b, u - f*v ∈ J.zero (a+b) := by
  have h' (i) : ∃ y ∈ M.ring b i, u i - f i*y ∈ J.part (a+b) i := by
    obtain ⟨y,hy,he⟩ := (cut hf).zero_iff.mp g i
    exact ⟨y,by simpa using hy,he⟩
  choose v hv e using h'
  have he : u - f*v ∈ J.zero (a+b) := J.zero_iff.mpr e
  have hs : f*v ∈ J.sections (a+b) := by
    simpa using Submodule.sub_mem _ h (J.zero_le _ he)
  refine ⟨v,⟨hv,fun i l => ?_⟩,he⟩
  apply (kernelOn hf (Submodule.sub_mem _ (M.full.other (a := b) (l := l) (hv l) i)
    (M.full.own (a := b) (i := i) (hv i) l))).mpr
  have h₁ := J.onMul (M.full.other (a := b) (l := l) (hv l) i) (hf.2 i l)
  rw [add_comm b] at h₁
  have h₂ := Submodule.sub_mem _ (hs.2 i l) h₁
  rw [Pi.mul_apply,Pi.mul_apply,show f l * v l - f i * v i - v l * (f l - f i) =
    f i * (v l - v i) by ring] at h₂
  exact h₂

end BCHM.NR.Tile.Closed
end

/-! Relations among the coordinates on a fixed affine cover. The first
relation glues local liftings. The second provides a uniform bound for
lifting through an extension, once lifting in each column is known. -/
@[expose] public noncomputable section
open scoped Classical
universe u v w
namespace BCHM.NR.Tile
variable {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Field F] [Algebra k F]

def Frame.X (M : Frame k F ι) (i : ι) : ι → F := fun _ => M.h i

namespace Closed
variable {M : Frame k F ι} {a b : W} {x : F} {i l : ι} {u v : ι → F}
variable (J : Closed M)

lemma act (i) (h : u ∈ J.sections a) : M.X i * u ∈ J.sections (H+a) := J.sectionMul (J.coord i) h
lemma actZero (i) (h : u ∈ J.zero a) : M.X i * u ∈ J.zero (H+a) := J.zeroMul (J.coord i) h

lemma divide (h : ∀ i : ι, M.X i * u ∈ J.zero (H+a)) : u ∈ J.zero a := by
  apply J.zero_iff.mpr
  intro i
  apply J.cancel 1
  rw [pow_one,step_one]
  exact J.zero_iff.mp (h i) i

lemma divideSections (h : ∀ i, M.X i * u ∈ J.sections (H+a)) : u ∈ J.sections a := by
  constructor
  · intro i
    apply M.full.cancel 1
    rw [pow_one,step_one]
    exact (h i).1 i
  intro i l
  have h' : M.h i*(u l-u i) ∈ J.overlap i l (H+a) := by
    rw [mul_sub];exact (h i).2 i l
  have g := J.onMul (M.full.own (i := i) (a := -H) (M.inverse i) l) h'
  rwa [inv_mul_cancel_left₀ (M.ne _),neg_add_cancel_left] at g

lemma glue (v : ι → ι → F) (h : ∀ i, v i ∈ J.sections (H+a))
    (g : ∀ i l, M.X i * v l - M.X l * v i ∈ J.zero (H+(H+a))) :
    ∃ u ∈ J.sections a, ∀ i, v i - M.X i * u ∈ J.zero (H+a) := by
  let u (i) := (M.h i)⁻¹ * v i i
  have e (i) : v i - M.X i*u ∈ J.zero (H+a) := by
    apply J.zero_iff.mpr
    intro l
    have h' := J.mul (M.inverse l) (J.zero_iff.mp (g l i) l)
    change (M.h l)⁻¹ * (M.h l * v i l - M.h i * v l l) ∈ J.part _ _ at h'
    rw [neg_add_cancel_left,mul_sub,inv_mul_cancel_left₀ (M.ne _),mul_left_comm] at h'
    exact h'
  refine ⟨u,J.divideSections (fun i => ?_),e⟩
  simpa using Submodule.sub_mem _ (h i) (J.zero_le _ (e i))

def Generates [Fintype ι] (a : W) : Prop :=
  ∀ u ∈ J.sections (H+a), ∃ v : ι → ι → F, (∀ i, v i ∈ J.sections a) ∧
    u - ∑ i, M.X i * v i ∈ J.zero (H+a)

def Cycle (a : W) (u : ι → ι → ι → F) : Prop :=
  (∀ i l, u i l ∈ J.sections (H+a)) ∧
    ∀ i l r, M.X i * u l r - M.X l * u i r + M.X r * u i l ∈ J.zero (H+(H+a))

def Relations (a : W) : Prop :=
  ∀ u, J.Cycle a u → ∃ v : ι → ι → F, (∀ i, v i ∈ J.sections a) ∧
    ∀ i l, u i l - (M.X i * v l - M.X l * v i) ∈ J.zero (H+a)

def Lifts (K : Closed M) (a : W) (u : ι → F) : Prop :=
  ∃ v ∈ J.sections a, u - v ∈ K.zero a

def Surjects (K : Closed M) (a : W) : Prop :=
  ∀ u ∈ K.sections a, J.Lifts K a u

variable {J} {K : Closed M} {f : ι → F}

lemma Lifts.act (h : J.Lifts K a u) (i) : J.Lifts K (H+a) (M.X i*u) := by
  obtain ⟨v,hv,h⟩ := h
  exact ⟨_,J.act i hv,by rw [← mul_sub];exact K.actZero i h⟩

lemma Surjects.next [Fintype ι] (h : J.Surjects K a) (g : K.Generates a) :
    J.Surjects K (H+a) := by
  intro u hu
  obtain ⟨v,hv,e⟩ := g u hu
  choose w hw he using fun i => h _ (hv i)
  refine ⟨∑ i, M.X i * w i,Submodule.sum_mem _ (fun i _ => J.act i (hw i)),?_⟩
  have h' : (∑ i, M.X i * v i) - ∑ i, M.X i * w i ∈ K.zero (H+a) := by
    rw [← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun i _ => by rw [← mul_sub]; exact K.actZero i (he i)
  simpa using Submodule.add_mem _ e h'

set_option maxHeartbeats 800000 in
lemma liftDown (hf : f ∈ J.sections a) (hr : (kernel hf).Relations (H+b))
    (hu : u ∈ (cut hf).sections (a+b))
    (h : ∀ i, J.Lifts (cut hf) (H+(a+b)) (M.X i*u)) : J.Lifts (cut hf) (a+b) u := by
  choose v hv he using h
  have d (i l) : M.X i * v l - M.X l * v i ∈ J.sections (a+(H+(H+b))) := by
    rw [add_left_comm a H,add_left_comm a H]
    exact Submodule.sub_mem _ (J.act i (hv l)) (J.act l (hv i))
  have d' (i l) : M.X i * v l - M.X l * v i ∈ (cut hf).zero (a+(H+(H+b))) := by
    rw [add_left_comm a H,add_left_comm a H]
    have h := Submodule.sub_mem _ ((cut hf).actZero l (he i)) ((cut hf).actZero i (he l))
    rw [mul_sub,mul_sub,mul_left_comm (M.X l),sub_sub_sub_cancel_left] at h
    exact h
  choose p hp e using fun i l => factor hf (d i l) (d' i l)
  have hc : (kernel hf).Cycle (H+b) p := by
    refine ⟨hp,fun i l r => ?_⟩
    apply (kernelZero hf (Submodule.add_mem _
      (Submodule.sub_mem _ ((kernel hf).act i (hp l r)) ((kernel hf).act l (hp i r)))
      ((kernel hf).act r (hp i l)))).mp
    have h := Submodule.neg_mem _ (Submodule.add_mem _
      (Submodule.sub_mem _ (J.actZero i (e l r)) (J.actZero l (e i r))) (J.actZero r (e i l)))
    rw [add_left_comm H a] at h
    convert h using 1
    ring
  obtain ⟨q,hq,eq⟩ := hr p hc
  let z i := v i - f*q i
  have hz (i) : z i ∈ J.sections (H+(a+b)) := by
    apply Submodule.sub_mem _ (hv i)
    rw [add_left_comm H a]
    exact multiply hf (hq i)
  have hd (i l) : M.X i * z l - M.X l * z i ∈ J.zero (H+(H+(a+b))) := by
    have g := kernelZero hf (Submodule.sub_mem _ (hp i l)
      (Submodule.sub_mem _ ((kernel hf).act i (hq l)) ((kernel hf).act l (hq i))))
    have h := Submodule.add_mem _ (e i l) (g.mpr (eq i l))
    rw [add_left_comm a H,add_left_comm a H] at h
    unfold z
    convert h using 1
    ring
  obtain ⟨w,hw,ew⟩ := J.glue z hz hd
  refine ⟨w,hw,(cut hf).divide (fun i => ?_)⟩
  have hfq := cutMul hf (hq i)
  rw [add_left_comm a H] at hfq
  have h' := Submodule.add_mem _ (Submodule.add_mem _ (he i) hfq) (zeroLE (toCut hf) (ew i))
  unfold z at h'
  convert h' using 1
  ring

end Closed
end BCHM.NR.Tile
end

/-! Stabilization of section counts from two hyperplane differences.
Once both differences stabilize separately in each column, the eventual
gap between columns is linear. The fixed-row bound forces this gap to
vanish. A strict drop consumes at least one unit, so there is a common
stabilization index as well. -/
@[expose] public section
namespace BCHM.NR.Tile

theorem stabilize (h : ℤ → ℤ → ℤ) (u v : ℤ → ℤ)
    (hb : ∀ m, ∃ B, ∀ j, h m j ≤ B)
    (he : ∀ j, ∃ M, ∀ m ≥ M, h (m+1) j - h m j = u m ∧
      h (m+1) (j+1) - h m j = v m)
    (hu : ∃ M, ∀ m ≥ M, ∀ j, h (m+1) j - h m j ≤ u m ∧
      (h (m+1) j - h m j = u m → h (m+2) j - h (m+1) j = u (m+1))) :
    ∃ M, ∀ m ≥ M, ∀ j, h (m+1) j - h m j = u m ∧ h m j = h m 0 := by
  choose n hn using he
  obtain ⟨N,hN⟩ := hu
  let M (j : ℤ) := max (n j) (max (n 0) N)
  let b (j : ℤ) := h (M j) j - h (M j) 0
  have gap (j m : ℤ) (hm : M j ≤ m) : h m j - h m 0 = b j := by
    induction m, hm using Int.leInduction with
    | base => rfl
    | succ m hm ih =>
      have h₁ := (hn j m (by unfold M at hm;omega)).1
      have h₂ := (hn 0 m (by unfold M at hm;omega)).1
      omega
  have add (j) : b (j+1) = b j + b 1 := by
    let m := max (M 1) (max (M j) (M (j+1)))
    have h₁ := (hn j m (by unfold m M;omega)).2
    have h₂ := (hn 0 m (by unfold m M;omega)).2
    rw [zero_add] at h₂
    have h₃ := gap j m (by unfold m;omega)
    have h₄ := gap 1 (m+1) (by unfold m;omega)
    have h₅ := gap (j+1) (m+1) (by unfold m;omega)
    omega
  let V := max (n 0) N
  have mono (m r j : ℤ) (hm : V ≤ m) (hr : m ≤ r) :
      h r j - h r 0 ≤ h m j - h m 0 := by
    induction r, hr using Int.leInduction with
    | base => exact le_rfl
    | succ r hr ih =>
      have hu := (hN r (by unfold V at hm;omega) j).1
      have hz := (hn 0 r (by unfold V at hm;omega)).1
      omega
  have bound (m j : ℤ) (hm : V ≤ m) : b j ≤ h m j - h m 0 := by
    rw [← gap j (max m (M j)) (le_max_right _ _)]
    exact mono _ _ _ hm (le_max_left _ _)
  obtain ⟨B,hB⟩ := hb V
  have hbound (j : ℤ) : b j ≤ B - h V 0 :=
    (bound _ _ le_rfl).trans (sub_le_sub (hB j) le_rfl)
  have bz : b 0 = 0 := sub_self _
  have hb' : ∀ j : ℤ, b j = 0 := by
    have e : b 1 = 0 := by
      by_contra hneq
      have big (r : ℕ) : ∃ j, (r : ℤ) ≤ b j := by
        induction r with
        | zero => exact ⟨0,by omega⟩
        | succ r ih =>
          obtain ⟨j,hj⟩ := ih
          by_cases hp : 0 < b 1
          · exact ⟨j+1,by have := add j;omega⟩
          · exact ⟨j-1,by have he := add (j-1); rw [sub_add_cancel] at he;omega⟩
      obtain ⟨j,hj⟩ := big ((B - h V 0).toNat+1)
      have := hbound j
      omega
    intro j
    induction j using Int.induction_on with
    | zero => exact bz
    | succ n ih => rw [add,ih,e,add_zero]
    | pred n ih =>
      have h := add (-(n:ℤ)-1)
      rw [sub_add_cancel,e,add_zero] at h
      exact h.symm.trans ih
  have nonneg (m j) (hm : V ≤ m) : 0 ≤ h m j - h m 0 := hb' j ▸ bound m j hm
  have drop (r : ℕ) (j) (hbad : h (V+r+1) j - h (V+r) j ≠ u (V+r)) :
      h (V+r) j - h (V+r) 0 + r ≤ h V j - h V 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      push_cast at hbad ⊢
      have hp := hN (V+r) (by unfold V;omega) j
      have he : h (V+r+1) j - h (V+r) j ≠ u (V+r) := by
        intro he
        have h := hp.2 he
        rw [show V + (r + 1 : ℤ) = V + r + 1 by omega] at hbad
        exact hbad (by rw [show V+r+1+1 = V+r+2 by omega]; exact h)
      have h₁ := ih he
      have h₂ := (hn 0 (V+r) (by unfold V;omega)).1
      rw [show V+(r+1:ℤ) = V+r+1 by omega]
      omega
  let m₀ := V + (B - h V 0) + 1
  have hgood (m j : ℤ) (hm : m₀ ≤ m) : h (m+1) j - h m j = u m := by
    have h₀ := hB 0
    have hm' : V ≤ m := by unfold m₀ at hm;omega
    by_contra h
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, m = V+r := ⟨(m-V).toNat,by omega⟩
    have h₁ := drop r j h
    have h₂ := nonneg _ j hm'
    have h₃ := hB j
    unfold m₀ at hm
    omega
  refine ⟨m₀,fun m hm j => ⟨hgood m j hm,?_⟩⟩
  have hg (r : ℤ) (hr : m ≤ r) : h r j - h r 0 = h m j - h m 0 := by
    induction r, hr using Int.leInduction with
    | base => rfl
    | succ r hr ih =>
      have h₁ := hgood r j (hm.trans hr)
      have h₂ := hgood r 0 (hm.trans hr)
      omega
  exact sub_eq_zero.mp ((hg _ (le_max_left m (M j))).symm.trans
    ((gap j _ (le_max_right m (M j))).trans (hb' j)))

end BCHM.NR.Tile
end

/-! Section counts in a divisor sequence. Equality means every section
of the quotient can be lifted. -/
@[expose] public noncomputable section
open scoped Classical
open Module
universe u v w
namespace BCHM.NR.Tile.Closed
variable {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Field F] [Algebra k F]
variable {M : Frame k F ι} {a b : W} {f x y : ι → F}
variable (J : Closed M)

abbrev null (a : W) := (J.zero a).comap (J.sections a).subtype
abbrev V (a : W) := (J.sections a) ⧸ J.null a
def dim (a : W) : ℤ := finrank k (J.V a)
def HasFinite (a : W) : Prop := Module.Finite k (J.V a)
lemma nonneg (a : W) : 0 ≤ J.dim a := Int.natCast_nonneg _

def cl (h : x ∈ J.sections a) : J.V a := Submodule.Quotient.mk (⟨x,h⟩ : J.sections a)

lemma cl_eq (h : x ∈ J.sections a) (g : y ∈ J.sections a) :
    J.cl h = J.cl g ↔ x-y ∈ J.zero a := Submodule.Quotient.eq _

lemma cl_zero (h : x ∈ J.sections a) : J.cl h = 0 ↔ x ∈ J.zero a :=
  Submodule.Quotient.mk_eq_zero _

lemma rep (u : J.V a) : ∃ x, ∃ h : x ∈ J.sections a, J.cl h = u := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  exact ⟨_,x.property,rfl⟩

variable {J} {K : Closed M}

def project (h : ∀ a i, J.part a i ≤ K.part a i) (a : W) : J.V a →ₗ[k] K.V a :=
  Submodule.mapQ _ _ (Submodule.inclusion (sectionLE h)) (fun _ hx => zeroLE h hx)

lemma project_surj (h : ∀ a i, J.part a i ≤ K.part a i) :
    Function.Surjective (project h a) ↔ J.Surjects K a := by
  constructor
  · intro g u hu
    obtain ⟨v,hv⟩ := g (K.cl hu)
    obtain ⟨v,hv',rfl⟩ := J.rep v
    exact ⟨_,hv',(K.cl_eq hu (sectionLE h hv')).mp hv.symm⟩
  · intro g u
    obtain ⟨x,hx,rfl⟩ := K.rep u
    obtain ⟨v,hv,h⟩ := g x hx
    exact ⟨J.cl hv,((K.cl_eq hx _).mpr h).symm⟩

def includeMul (hf : f ∈ J.sections a) (b : W) :
    (kernel hf).V b →ₗ[k] J.V (a+b) :=
  let p : (kernel hf).sections b →ₗ[k] J.sections (a+b) :=
    (LinearMap.mulLeft k f).restrict (fun _ h => multiply hf h)
  Submodule.mapQ _ _ p (fun x hx => (kernelZero hf x.property).mpr hx)

lemma include_inj (hf : f ∈ J.sections a) (b) : Function.Injective (includeMul hf b) := by
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (kernel hf).rep x
  change (kernel hf).cl hy = 0
  exact ((kernel hf).cl_zero hy).mpr ((kernelZero hf hy).mp
    ((J.cl_zero (multiply hf hy)).mp hx))

lemma exactSequence (hf : f ∈ J.sections a) (b) :
    Function.Exact (includeMul hf b) (project (toCut hf) (a+b)) := by
  intro x
  obtain ⟨u,h,rfl⟩ := J.rep x
  change (cut hf).cl (sectionLE (toCut hf) h) = 0 ↔ _
  rw [(cut hf).cl_zero]
  constructor
  · intro he
    obtain ⟨v,hv,e⟩ := factor hf h he
    exact ⟨(kernel hf).cl hv,((J.cl_eq h (multiply hf hv)).mpr e).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨v,hv,rfl⟩ := (kernel hf).rep y
    have e := (J.cl_eq h (multiply hf hv)).mp hy.symm
    have g := Submodule.add_mem _ (zeroLE (toCut hf) e) (cutMul hf hv)
    simpa using g

lemma finiteMid (hf : f ∈ J.sections a) (h : (kernel hf).HasFinite b) (g : (cut hf).HasFinite (a+b)) :
    J.HasFinite (a+b) := by
  unfold HasFinite at *
  let p := project (toCut hf) (a+b)
  have he : LinearMap.ker p = LinearMap.range (includeMul hf b) :=
    LinearMap.exact_iff.mp (exactSequence hf b)
  have hk : Module.Finite k (LinearMap.ker p) := by rw [he]; infer_instance
  have hq := Module.Finite.equiv p.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker p)

lemma counts (hf : f ∈ J.sections a) (h : (kernel hf).HasFinite b) (g : (cut hf).HasFinite (a+b)) :
    J.dim (a+b) - (kernel hf).dim b ≤ (cut hf).dim (a+b) ∧
    (J.dim (a+b) - (kernel hf).dim b = (cut hf).dim (a+b) ↔ J.Surjects (cut hf) (a+b)) := by
  have hJ := finiteMid hf h g
  unfold HasFinite at *
  let p := project (toCut hf) (a+b)
  have he : LinearMap.ker p = LinearMap.range (includeMul hf b) :=
    LinearMap.exact_iff.mp (exactSequence hf b)
  have hd := p.finrank_range_add_finrank_ker
  rw [he,LinearMap.finrank_range_of_inj (include_inj hf b)] at hd
  have hu := (LinearMap.range p).finrank_le
  unfold dim
  refine ⟨by omega,?_⟩
  rw [← project_surj (toCut hf),← LinearMap.range_eq_top]
  change _ ↔ LinearMap.range p = ⊤
  constructor
  · intro h
    exact Submodule.eq_top_of_finrank_eq (by omega)
  · intro h
    rw [h,finrank_top] at hd
    omega

end BCHM.NR.Tile.Closed
end
