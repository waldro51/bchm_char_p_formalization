module

public import BCHM.Session5.MatrixExtension
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-! A regular function preserves the image of all homogeneous words
of any sufficiently large fixed degree. -/
@[expose] public noncomputable section
open scoped Classical
universe u v w
namespace BCHM.NR.Tile
variable {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Field F] [Algebra k F]

abbrev Frame.forms (M : Frame k F ι) := Submodule.span k (Set.range M.h)

namespace Closed
variable {M : Frame k F ι} {J : Closed M} {a b : W} {f : ι → F}
variable [Fintype ι]

def monomial (M : Frame k F ι) (e : ι → ℕ) : F := ∏ i, M.h i ^ e i

lemma mono_mem (M : Frame k F ι) (e : ι → ℕ) : monomial M e ∈ M.forms ^ wt e := by
  unfold monomial wt
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [Submodule.one_eq_span]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,pow_add]
    exact Submodule.mul_mem_mul
      (Submodule.pow_mem_pow M.forms (Submodule.subset_span (Set.mem_range_self i)) _) ih

lemma mono_add (M : Frame k F ι) (e d : ι → ℕ) :
    monomial M (e+d) = monomial M e * monomial M d := by
  simp [monomial,pow_add,Finset.prod_mul_distrib]

lemma mono_single (M : Frame k F ι) (i : ι) (n : ℕ) :
    monomial M (Pi.single i n) = M.h i ^ n := by
  simp [monomial,Pi.single_apply]

lemma forms_induct (M : Frame k F ι) (n : ℕ) (S : Submodule k F)
    (h : ∀ e : ι → ℕ, wt e = n → monomial M e ∈ S) : M.forms ^ n ≤ S := by
  induction n generalizing S with
  | zero =>
    rw [pow_zero,Submodule.one_eq_span,Submodule.span_singleton_le_iff_mem]
    simpa [monomial] using h 0 (by simp [wt])
  | succ n ih =>
    rw [pow_succ]
    apply Submodule.mul_le.mpr
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      apply ih (S.comap (LinearMap.mulRight k (M.h i))) _ hx
      intro e he
      change monomial M e * M.h i ∈ S
      have h' := h (e + Pi.single i 1) (by rw [wt_add,he];simp [wt,Pi.single_apply])
      simpa only [mono_add,mono_single,pow_one] using h'
    | zero => simp
    | add _ _ _ _ h g => rw [mul_add];exact S.add_mem h g
    | smul r _ _ h => rw [mul_smul_comm];exact S.smul_mem r h

lemma forms_mem (M : Frame k F ι) (n : ℕ) (i : ι) : M.forms ^ n ≤ M.ring (step n) i := by
  apply forms_induct
  intro e he
  subst n
  have h := (word_mem M.base e).1 i
  simpa [word,Frame.X,monomial,Finset.prod_apply] using h

lemma form_at (h : f ∈ J.sections 0) (l : ι) :
    ∃ n : ℕ, ∃ t ∈ M.forms ^ n, M.X l ^ n * f - (fun _ => t) ∈ J.zero (step n) := by
  obtain ⟨n,hn⟩ := M.words (h.1 l)
  choose m hm using fun i => show ∃ m, M.h l ^ m * (f l-f i) ∈ J.part (step m+0) i from h.2 i l
  let q := Finset.univ.sup m
  refine ⟨q+n,M.h l ^ (q+n)*f l,?_,J.zero_iff.mpr fun i => ?_⟩
  · rw [pow_add,pow_add,mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow M.forms (Submodule.subset_span (Set.mem_range_self _)) _) hn
  · have h₁ : m i ≤ q := Finset.le_sup (f := m) (Finset.mem_univ _)
    have h₂ := Submodule.neg_mem _ (J.raise (hm i) _ (h₁.trans (Nat.le_add_right q n)))
    simpa [Frame.X,mul_sub] using h₂

theorem stableWords (h : f ∈ J.sections 0) :
    ∃ n : ℕ, ∀ x ∈ M.forms ^ n, ∃ t ∈ M.forms ^ n,
      (fun _ => x) * f - (fun _ => t) ∈ J.zero (step n) := by
  choose n p hp e using form_at h
  let B := Fintype.card ι * Finset.univ.sup n + 1
  let S : Submodule k F := {
    carrier := {x | ∃ t ∈ M.forms ^ B, (fun _ => x)*f - (fun _ => t) ∈ J.zero (step B)}
    zero_mem' := ⟨0,by simp,by
      change (0 : ι → F) * f - 0 ∈ _
      simp⟩
    add_mem' := by
      rintro x y ⟨u,hu,g⟩ ⟨v,hv,g'⟩
      refine ⟨u+v,Submodule.add_mem _ hu hv,?_⟩
      change ((fun _ => x) + (fun _ => y)) * f - ((fun _ => u) + (fun _ => v)) ∈ _
      rw [add_mul,add_sub_add_comm]
      exact Submodule.add_mem _ g g'
    smul_mem' := by
      rintro c x ⟨u,hu,g⟩
      refine ⟨c • u,Submodule.smul_mem _ c hu,?_⟩
      change (c • (fun _ => x)) * f - (c • (fun _ => u)) ∈ _
      rw [smul_mul_assoc,← smul_sub]
      exact Submodule.smul_mem _ c g }
  refine ⟨B,show M.forms ^ B ≤ S from forms_induct M B S ?_⟩
  intro d hd
  obtain ⟨i,hi⟩ : ∃ i, n i ≤ d i := by
    by_contra! g
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (g i).le.trans (Finset.le_sup (f := n) (Finset.mem_univ i)))
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at ht
    unfold wt B at hd
    omega
  let z : ι → ℕ := Pi.single i (n i)
  have hz : z ≤ d := by
    intro l
    by_cases he : l = i
    · subst l;simpa [z] using hi
    simp [z,he]
  have hd' : d-z+z = d := funext fun l => Nat.sub_add_cancel (hz l)
  have hz' : wt z = n i := by simp [z,wt,Pi.single_apply]
  have h₁ : wt (d-z) + n i = B := by rw [← hz',← wt_add,hd',hd]
  have h₂ : monomial M d = monomial M (d-z) * M.h i ^ n i :=
    calc
      _ = monomial M ((d-z)+z) := by rw [hd']
      _ = _ := by rw [mono_add];exact congrArg _ (mono_single M i _)
  refine ⟨monomial M (d-z)*p i,?_,?_⟩
  · rw [← h₁,pow_add]
    exact Submodule.mul_mem_mul (mono_mem M _) (hp i)
  · have h₃ := J.zeroMul (J.constant (fun l => forms_mem M _ l (mono_mem M (d-z)))) (e i)
    rw [← step_add,h₁] at h₃
    rw [h₂]
    apply J.zero_iff.mpr
    intro l
    have h₄ := J.zero_iff.mp h₃ l
    simpa [Frame.X,mul_sub,mul_assoc] using h₄

end Closed
end BCHM.NR.Tile
end

/-! A regular function on a nonempty integral projective closed subscheme
is a scalar, by its action on a finite nonzero space of words. -/
@[expose] public noncomputable section
open scoped Classical
universe u v w
namespace BCHM.NR.Tile.Closed
variable {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Field F] [Algebra k F] [Fintype ι]
variable {M : Frame k F ι} {J : Closed M} {a : W} {f : ι → F}

def con (J : Closed M) (n : ℕ) : ↥(M.forms ^ n) →ₗ[k] J.V (step n) :=
  let p : ↥(M.forms ^ n) →ₗ[k] J.sections (step n) := {
    toFun x := ⟨fun _ => x.val,J.constant (fun i => forms_mem M _ i x.property)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  (J.null _).mkQ.comp p

lemma acts (h : f ∈ J.sections 0) {u} (hu : u ∈ J.sections a) : f*u ∈ J.sections a := by
  simpa using J.sectionMul h hu

def byFunc (h : f ∈ J.sections 0) (a : W) : Module.End k (J.V a) :=
  let p : J.sections a →ₗ[k] J.sections a :=
    (LinearMap.mulLeft k f).restrict (fun _ hu => acts h hu)
  Submodule.mapQ _ _ p (fun x hx => by
    change f*x.val ∈ J.zero a
    simpa using J.zeroMul h (show x.val ∈ J.zero a from hx))

lemma actCon (h : f ∈ J.sections 0) (n : ℕ)
    (hn : ∀ x ∈ M.forms ^ n, ∃ t ∈ M.forms ^ n,
      (fun _ => x) * f - (fun _ => t) ∈ J.zero (step n))
    (v : J.V (step n)) (hv : v ∈ LinearMap.range (J.con n)) :
    byFunc h (step n) v ∈ LinearMap.range (J.con n) := by
  obtain ⟨x,rfl⟩ := hv
  obtain ⟨t,ht,e⟩ := hn _ x.property
  have hc := J.constant (fun i => forms_mem M n i x.property)
  refine ⟨⟨t,ht⟩,?_⟩
  symm
  apply (J.cl_eq (acts h hc) (J.constant (fun i => forms_mem M n i ht))).mpr
  rw [mul_comm]
  exact e

lemma Domain.powers (hd : J.Domain) {l} (hn : M.X l ∉ J.zero H) (n : ℕ) :
    M.X l ^ n ∉ J.zero (step n) := by
  induction n with
  | zero =>
    rw [pow_zero,step_zero]
    intro h
    apply hn
    change (fun _ => M.h l) ∈ J.zero H
    simpa only [mul_one,add_zero] using J.zeroMul (J.coord l) h
  | succ n ih =>
    rw [pow_succ,step_add,step_one]
    exact hd.mul (pow_mem J _ _) ih (J.coord l) hn

lemma scalar [IsAlgClosed k] (hd : J.Domain) {l} (hn : M.X l ∉ J.zero H)
    (h : f ∈ J.sections 0) : ∃ c : k, f - c • (1 : ι → F) ∈ J.zero 0 := by
  obtain ⟨n,hB⟩ := stableWords h
  let S := LinearMap.range (J.con n)
  have hf : M.forms.FG := Submodule.fg_span (Set.finite_range _)
  have : Module.Finite k ↥(M.forms ^ n) := Module.Finite.of_fg (hf.pow n)
  have : Module.Finite k S := inferInstanceAs (Module.Finite k (LinearMap.range (J.con n)))
  have hs : J.cl (pow_mem J l n) ∈ S := by
    refine ⟨⟨M.h l ^ n,Submodule.pow_mem_pow M.forms (Submodule.subset_span (Set.mem_range_self _)) _⟩,?_⟩
    apply (J.cl_eq (J.constant (fun i => forms_mem M n i
      (Submodule.pow_mem_pow M.forms (Submodule.subset_span (Set.mem_range_self l)) n))) (pow_mem J l n)).mpr
    have e : M.X l ^ n = fun _ => M.h l ^ n := by ext; simp [Frame.X]
    rw [e,sub_self]
    exact Submodule.zero_mem _
  have : Nontrivial S := ⟨⟨⟨_,hs⟩,0,fun e => hd.powers hn n
    ((J.cl_zero _).mp (congrArg Subtype.val e))⟩⟩
  let p : Module.End k S := (byFunc h (step n)).restrict (actCon h n hB)
  obtain ⟨c,hc⟩ := p.exists_eigenvalue
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  have hx' : x.val ≠ 0 := fun e => hx.2 (Subtype.ext e)
  have e : byFunc h _ x.val = c • x.val := congrArg Subtype.val hx.apply_eq_smul
  obtain ⟨u,hu,hu'⟩ := J.rep x.val
  rw [← hu'] at e hx'
  have hv := Submodule.smul_mem _ c hu
  have hst := (J.cl_eq (acts h hu) hv).mp e
  have h1 : (1 : ι → F) ∈ J.sections 0 := J.constant M.one
  refine ⟨c,?_⟩
  by_contra hn'
  apply hx'
  apply (J.cl_zero hu).mpr
  apply hd.cancel (Submodule.sub_mem _ h (Submodule.smul_mem _ c h1)) hn' hu
  rwa [sub_mul,smul_mul_assoc,one_mul,zero_add]

end BCHM.NR.Tile.Closed
end

/-! The case where a negative row contains a section. Numerical
triviality supplies a positive multiple with a small opposite twist.
It follows that the coordinate of a nonempty chart is a unit. -/
@[expose] public noncomputable section
open scoped Classical
universe u v w
namespace BCHM.NR.Tile.Closed
variable {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Field F] [Algebra k F] [Fintype ι]
variable {M : Frame k F ι} {J : Closed M} {a b : W} {l : ι}

def Has (J : Closed M) (a : W) : Prop := ∃ f ∈ J.sections a, f ∉ J.zero a

lemma Has.plus (ha : J.Has a) (hb : J.Has b) (hd : J.Domain) : J.Has (a+b) := by
  obtain ⟨_,h,h'⟩ := ha
  obtain ⟨_,g,g'⟩ := hb
  exact ⟨_,J.sectionMul h g,hd.mul h h' g g'⟩

lemma Has.multiple (ha : J.Has a) (hd : J.Domain) (n : ℕ) : J.Has (n • a) := by
  induction n with
  | zero =>
    rw [zero_smul]
    refine ⟨1,J.constant M.one,fun h => ?_⟩
    obtain ⟨_,g,g'⟩ := ha
    exact g' (by simpa using J.zeroMul g h)
  | succ n ih => rw [succ_nsmul];exact ih.plus ha hd

lemma Has.all (h : J.Has H) (hp : J.Has (1,1)) (hq : J.Has (1,-1))
    (hd : J.Domain) (ha : J.Has a) (hn : a.1 < 0)
    (hb : ∃ e : ℕ, 0 < e ∧ J.Has ((e : ℤ),-2 * e * a.2)) :
    ∀ w : W, J.Has w := by
  obtain ⟨e,he,hb⟩ := hb
  let t := -1 - ((2 : ℤ)*e*a.1 + e)
  have ht : 0 ≤ t := by
    have he' : (1 : ℤ) ≤ e := by omega
    have hn' : a.1 ≤ -1 := by omega
    unfold t
    nlinarith
  have hm : J.Has (-H) := by
    have hw := ((ha.multiple hd (2*e)).plus hb hd).plus (h.multiple hd t.toNat) hd
    convert hw using 1
    ext <;> simp [H,nsmul_eq_mul,Int.toNat_of_nonneg ht,t]
  have hl : J.Has L := by convert hp.plus hm hd using 1; decide
  have hl' : J.Has (-L) := by convert hq.plus hm hd using 1; decide
  rintro ⟨m,j⟩
  have hw := ((h.multiple hd m.toNat).plus (hm.multiple hd (-m).toNat) hd).plus
    ((hl.multiple hd j.toNat).plus (hl'.multiple hd (-j).toNat) hd) hd
  convert hw using 1
  ext <;> simp [H,L] <;> omega

variable [IsAlgClosed k]

lemma Has.span (hd : J.Domain) (hn : M.X l ∉ J.zero H)
    (ha : J.Has (-a)) {f : ι → F} (hf : f ∈ J.sections a) (hf' : f ∉ J.zero a) :
    ∀ u ∈ J.sections a, ∃ c : k, u - c • f ∈ J.zero a := by
  obtain ⟨g,hg,hg'⟩ := ha
  have reg {x} (hx : x ∈ J.sections a) : g*x ∈ J.sections 0 := by simpa using J.sectionMul hg hx
  obtain ⟨c,hc⟩ := scalar hd hn (reg hf)
  have hc' : c ≠ 0 := by
    intro e
    apply hd.mul hg hg' hf hf'
    simpa [e] using hc
  intro u hu
  obtain ⟨d,hd'⟩ := scalar hd hn (reg hu)
  refine ⟨d/c,hd.cancel hg hg' (Submodule.sub_mem _ hu (Submodule.smul_mem _ _ hf)) ?_⟩
  have e := Submodule.sub_mem _ hd' (Submodule.smul_mem _ (d/c) hc)
  rw [smul_sub,smul_smul,div_mul_cancel₀ _ hc',sub_sub_sub_cancel_right] at e
  rwa [mul_sub,mul_smul_comm,neg_add_cancel]

lemma Has.rank (hd : J.Domain) (hn : M.X l ∉ J.zero H)
    (h : ∀ a, J.Has a) (a : W) : J.HasFinite a ∧ J.dim a = 1 := by
  obtain ⟨f,hf,hf'⟩ := h a
  let p := LinearMap.toSpanSingleton k (J.V a) (J.cl hf)
  have hp : Function.Bijective p := by
    constructor
    · apply (injective_iff_map_eq_zero p).mpr
      intro c e
      have e' : c • J.cl hf = 0 := e
      exact (smul_eq_zero.mp e').resolve_right (fun e => hf' ((J.cl_zero hf).mp e))
    · intro x
      obtain ⟨u,hu,rfl⟩ := J.rep x
      obtain ⟨c,hc⟩ := Has.span hd hn (h _) hf hf' _ hu
      exact ⟨c,((J.cl_eq hu (Submodule.smul_mem _ c hf)).mpr hc).symm⟩
  let e := LinearEquiv.ofBijective p hp
  exact ⟨Module.Finite.of_surjective p hp.2,by simp [dim,← e.finrank_eq]⟩

lemma unitStable (hd : J.Domain) (hn : M.X l ∉ J.zero H)
    (h : ∀ a, J.Has a) : J.Stable := by
  have hr := Has.rank hd hn h
  refine ⟨fun a => (hr a).1,fun m => ⟨1,fun j => (hr _).2.le⟩,0,fun a _ =>
    ⟨(hr _).2.trans (hr _).2.symm,?_⟩⟩
  obtain ⟨x,hx,hx'⟩ := h a
  have lift (u) (hu : u ∈ J.sections (H+a)) :
      ∃ v ∈ J.sections a, u-M.X l*v ∈ J.zero (H+a) := by
    obtain ⟨c,hc⟩ := Has.span hd hn (h _) (J.act l hx) (hd.mul (J.coord l) hn hx hx') _ hu
    exact ⟨c • x,Submodule.smul_mem _ c hx,by rw [mul_smul_comm];exact hc⟩
  constructor
  · intro u hu
    obtain ⟨v,hv,e⟩ := lift u hu
    refine ⟨fun i => if i = l then v else 0,fun i => ?_,?_⟩
    · by_cases h : i = l <;> simp [h,hv]
    · simpa [mul_ite] using e
  · intro u hu
    choose v hv ev using fun i => lift _ (hu.1 l i)
    refine ⟨v,hv,fun i r => ?_⟩
    apply hd.cancel (J.coord l) hn (Submodule.sub_mem _ (hu.1 i r)
      (Submodule.sub_mem _ (J.act i (hv r)) (J.act r (hv i))))
    have h' := Submodule.add_mem _ (hu.2 l i r) (Submodule.sub_mem _
      (J.actZero i (ev r)) (J.actZero r (ev i)))
    change M.X l * _ ∈ _
    convert h' using 1
    ring

end BCHM.NR.Tile.Closed
end

/-! Uniform regularity by noetherian induction on closed subschemes.
The condition on opposite twists is the only numerical input. -/
@[expose] public noncomputable section
open scoped Classical
universe u v w
namespace BCHM.NR.Tile
variable {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Field F] [Algebra k F] [Fintype ι]
variable {M : Frame k F ι} {J : Closed M}

namespace Closed

lemma voidStable (h : ∀ a, J.sections a ≤ J.zero a) : J.Stable := by
  refine ⟨fun a => (vanished (h a)).1,fun m => ⟨0,fun j => (vanished (h _)).2.le⟩,
    0,fun a _ => ⟨(vanished (h _)).2.trans (vanished (h _)).2.symm,?_,?_⟩⟩
  · exact fun u hu => ⟨fun _ => 0,fun _ => Submodule.zero_mem _,by simpa using h _ hu⟩
  · exact fun u hu => ⟨fun _ => 0,fun _ => Submodule.zero_mem _,fun i l =>
      by simpa using h _ (hu.1 i l)⟩

lemma voidOf (h : ∀ i, M.X i ∈ J.zero H) : J.Stable := by
  apply voidStable
  intro a u hu
  apply J.divide
  intro i
  rw [mul_comm,add_comm H a]
  exact J.zeroMul hu (h i)

lemma positivePair (hd : J.Domain) {i} (hn : M.X i ∉ J.zero H)
    {p q : ι → F} (hp : p ∈ J.sections (1,1)) (hq : q ∈ J.sections (1,-1))
    (he : p * q = M.X i * M.X i) :
    p ∉ J.zero (1,1) ∧ q ∉ J.zero (1,-1) := by
  have h := hd.mul (J.coord i) hn (J.coord i) hn
  change M.X i * M.X i ∉ J.zero (H+H) at h
  rw [← he] at h
  constructor
  · intro g
    apply h
    rw [mul_comm]
    convert J.zeroMul hq g using 1
    exact congrArg J.zero (by decide)
  · intro g
    apply h
    convert J.zeroMul hp g using 1
    exact congrArg J.zero (by decide)

end Closed

structure Numerics (M : Frame k F ι) : Prop where
  pair : ∀ i, ∃ p q, p ∈ M.base.sections (1,1) ∧ q ∈ M.base.sections (1,-1) ∧
    p * q = M.X i * M.X i
  opposite : ∀ (J : Closed M) (i : ι), M.X i ∉ J.zero H →
    ∀ j : ℤ, ∃ e : ℕ, 0 < e ∧ J.Has ((e : ℤ),-2 * e * j)

theorem Frame.stable [IsAlgClosed k] (d : Numerics M) (J : Closed M) : J.Stable := by
  apply Closed.induction Closed.Stable _ J
  intro K ih
  by_cases hd : K.Domain
  · by_cases hh : ∀ i, M.X i ∈ K.zero H
    · exact Closed.voidOf hh
    obtain ⟨i,hi⟩ := not_forall.mp hh
    obtain ⟨p,q,hp,hq,e⟩ := d.pair i
    have h0 : ∀ a i, M.base.part a i ≤ K.part a i := fun _ _ => bot_le
    have hp' := Closed.sectionLE h0 hp
    have hq' := Closed.sectionLE h0 hq
    obtain ⟨hn,hg⟩ := Closed.positivePair hd hi hp' hq' e
    by_cases hv : ∀ a : W, a.1 < 0 → K.sections a ≤ K.zero a
    · exact Closed.rowStable hd hi hv (ih _ (Closed.cut_strict (K.coord i) hi))
        hp' hn (ih _ (Closed.cut_strict hp' hn))
    push Not at hv
    obtain ⟨a,ha,hg'⟩ := hv
    have has : K.Has a := by
      by_contra hu
      exact hg' (fun f hf => by_contra fun h => hu ⟨f,hf,h⟩)
    exact Closed.unitStable hd hi (Closed.Has.all ⟨_,K.coord i,hi⟩ ⟨p,hp',hn⟩ ⟨q,hq',hg⟩
      hd has ha (d.opposite K i hi _))
  · unfold Closed.Domain at hd
    push Not at hd
    obtain ⟨a,f,hf,hn,he⟩ := hd
    have hk := lt_of_le_of_ne (Closed.affine_le.mpr (Closed.toKernel hf))
      (fun h => he (Closed.eq_of_affine h.symm))
    exact Closed.extension hf (ih _ hk) (ih _ (Closed.cut_strict hf hn))

end BCHM.NR.Tile
end
