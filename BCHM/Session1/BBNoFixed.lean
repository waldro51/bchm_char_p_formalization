module

public import BCHM.Session1.BBDisplay
public import BCHM.Session1.Pencil
import BCHM.Session1.JetLength
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Nonnegativity of the square of a moving system on a surface.
Keeping the kernel in the two-section estimate gives a second
difference of section counts. Only ample twists are evaluated. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Session1.Top
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {D H : Divisor X}

/-- The kernel of the two-section map injects into the space with
one copy of the pencil removed. -/
theorem pencil_second_difference (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) (D : Divisor X) (h : Pencil H) :
    2 * hZero D ≤ hZero (D+H) + hZero (D-H) := by
  obtain ⟨hn,s,hs,hP⟩ := h
  let V := sections D 1
  let W := sections (D+H) 1
  let Z := sections (D-H) 1
  have : Module.Finite k V := Module.Finite.of_fg (sections_finite hx hu hπ _ _)
  have : Module.Finite k W := Module.Finite.of_fg (sections_finite hx hu hπ _ _)
  have : Module.Finite k Z := Module.Finite.of_fg (sections_finite hx hu hπ _ _)
  have hv (x : V) : x.val ∈ W := by
    by_cases he : x.val = 0
    · rw [he]; exact zero_mem _
    apply (mem hx he).mpr
    intro P
    rw [Finsupp.add_apply,← add_assoc]
    exact add_nonneg ((mem hx he).mp x.property P) (hn P)
  have hw (y : V) : s*y.val ∈ W :=
    sections_add D H (by
      rw [mul_comm s]
      exact Submodule.mul_mem_mul y.property ((mem hx hs).mpr (fun P => (hP P).1)))
  let g : V × V →ₗ[k] X.F := V.subtype.coprod (-((LinearMap.mulLeft k s).comp V.subtype))
  let f := LinearMap.codRestrict W g (fun z => add_mem (hv z.1) (neg_mem (hw z.2)))
  have eq (z : LinearMap.ker f) : z.val.1.val = s * z.val.2.val := by
    have e : z.val.1.val + -(s * z.val.2.val) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp z.property)
    rwa [← sub_eq_add_neg,sub_eq_zero] at e
  have him (z : LinearMap.ker f) : z.val.2.val ∈ Z := by
    by_cases hy : z.val.2.val = 0
    · rw [hy]; exact zero_mem _
    apply (mem hx hy).mpr
    intro P
    rw [Finsupp.sub_apply]
    by_cases hh : H P = 0
    · rw [hh,sub_zero]
      exact (mem hx hy).mp z.val.2.property P
    have ht : s*z.val.2.val ∈ sections D 1 := by rw [← eq]; exact z.val.1.property
    have hp := (mem hx (mul_ne_zero hs hy)).mp ht P
    rw [ord,Scheme.ord_mul hs hy,Int.cast_add] at hp
    have heq := (hP P).2 hh
    unfold ord at *
    linarith
  let j : LinearMap.ker f →ₗ[k] Z :=
    LinearMap.codRestrict Z ((V.subtype.comp (LinearMap.snd k V V)).comp
      (LinearMap.ker f).subtype) him
  have hj : Function.Injective j := by
    intro y z e
    have he : y.val.2.val = z.val.2.val := congrArg (fun a : Z => (a.val : X.F)) e
    exact Subtype.ext (Prod.ext (Subtype.ext (by rw [eq,eq,he])) (Subtype.ext he))
  change 2 * Module.finrank k V ≤ Module.finrank k W + Module.finrank k Z
  have hr := f.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,← two_mul] at hr
  rw [← hr]
  exact Nat.add_le_add (LinearMap.range f).finrank_le
    (LinearMap.finrank_le_finrank_of_injective hj)

end BCHM.Session1.Top
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.BB.Centres
open Session1 Line Products
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {H : Divisor X} {ι : Type} {s : ι → X.F}

/-- A general second section avoids the finitely many components of
the first. Dividing by the first section makes its divisor effective. -/
theorem Mobile.pencil [Infinite k] (hx : IsNormal X.S) (h : Mobile H s) :
    ∃ L : Divisor X, Cartier L ∧ LinEq L H ∧ Top.Pencil L := by
  obtain ⟨i,hi⟩ := h.generic
  have hr := hi.1
  obtain ⟨G,hG,_⟩ := principalExists _ hr
  let L := G+H
  have hc : Cartier L := cartier_add
    (show Cartier G from fun _ => ⟨⊤,s i,trivial,hr,fun P _ => hG.2 P⟩) h.cartier
  have hn : 0 ≤ L := by
    intro P
    unfold L
    rw [Finsupp.zero_apply,Finsupp.add_apply,hG.2]
    exact (Top.order hr).mp (h.sections i) P
  let V := Session1.sections H 1
  let Z : Option L.support → Submodule k V
    | none => ⊥
    | some P => (Session1.sections (H-P.val.divisor) 1).comap V.subtype
  have hz : ∀ j, Z j ≠ ⊤ := by
    intro j hj
    have ht (l : ι) : (⟨s l,Submodule.subset_span (h.sections l)⟩ : V) ∈ Z j :=
      by rw [hj]; exact Submodule.mem_top
    cases j with
    | none => exact hr (congrArg Subtype.val ((Submodule.mem_bot k).mp (ht i)))
    | some P =>
      obtain ⟨l,hl,W,hW,he⟩ := h.prime P.val
      have hw := (Top.mem hx (D := H-P.val.divisor) hl).mp (ht l) P.val
      have he' := he P.val hW
      simp only [Finsupp.sub_apply,Prime.divisor,Finsupp.single_eq_same] at hw
      rw [Nat.cast_one,one_mul] at he'
      linarith
  obtain ⟨t,ht⟩ := Submodule.exists_forall_notMem_of_forall_ne_top Z hz
  have ht0 : t.val ≠ 0 := fun e => ht none ((Submodule.mem_bot k).mpr (Subtype.ext e))
  have hu := (Top.mem hx (D := H) ht0).mp t.property
  have he (P : Prime X) : (ord P (t.val / s i) : ℝ) + L P = (ord P t.val : ℝ) + H P := by
    unfold L
    rw [ord,Scheme.ord_div _ ht0 hr,Int.cast_sub,Finsupp.add_apply,hG.2]
    unfold ord
    ring
  refine ⟨L,hc,⟨s i,by rw [show L-H = G from add_sub_cancel_right _ _];exact hG⟩,
    hn,t.val/s i,div_ne_zero ht0 hr,fun P => ?_⟩
  rw [he]
  refine ⟨hu P,fun hp => le_antisymm (not_lt.mp fun hpos =>
    ht (some ⟨P,Finsupp.mem_support_iff.mpr hp⟩) ?_) (hu P)⟩
  change t.val ∈ Session1.sections (H-P.divisor) 1
  refine (Top.mem hx ht0).mpr fun Q => ?_
  rw [Finsupp.sub_apply,Prime.divisor]
  by_cases eq : Q = P
  · subst Q
    obtain ⟨a,ha⟩ := coeff_integer h.cartier P
    rw [Finsupp.single_eq_same,ha]
    rw [ha] at hpos
    have hh : 0 < ord P t.val + a := by exact_mod_cast hpos
    have : 0 ≤ ord P t.val + (a-1) := by omega
    exact_mod_cast this
  rw [Finsupp.single_eq_of_ne eq,sub_zero]
  exact hu Q

private theorem pencilSquare [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X 2) (hc : Cartier H) (h : Top.Pencil H) :
    0 ≤ I.pair 0 H H := by
  have hπ := pointProjective hp
  obtain ⟨B,hB,_⟩ := effectiveAmple hx hπ
  have hb : IntegralAmple (X := X) (U := base k) X.toSpec B := ⟨hB.1,ampleOfCartier hB⟩
  obtain ⟨n,hn,hd,he⟩ := ((eventually_gt_atTop 0).and
    ((ample_twists hx (pointIso k) hb hc).and
      (ample_twists hx (pointIso k) hb (cartier_add hc hc)))).exists
  let A := n • B
  have ha := hb.multiple hn
  have lim (D : Divisor X) (ha : IntegralAmple (X := X) (U := base k) X.toSpec D) :=
    I.normalized D ha.1 ⟨base k,X.toSpec,pointIso k,hπ,ha.2⟩
  have hl : 2 * I.value (fun _ => H + A) ≤
      I.value (fun _ => H + H + A) + I.value (fun _ => A) := by
    apply le_of_tendsto_of_tendsto ((lim _ hd).const_mul 2) ((lim _ he).add (lim _ ha))
    filter_upwards with m
    have ht := Top.pencil_second_difference hx (pointIso k) hπ (m • (H+A)) (h.multiple m)
    rw [← smul_add m (H+A) H,← smul_sub m (H+A) H,add_right_comm H A H,add_sub_cancel_left] at ht
    rw [← mul_div_assoc,← add_div,← mul_add,mul_left_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast ht) (by positivity)) (by positivity)
  have hh := realCartier hc
  have hA := realCartier ha.1
  have sq {L : Divisor X} (hL : RCartier L) :
      I.value (fun _ => L+A) = I.pair 0 L L + 2 * I.pair 0 L A + I.pair 0 A A := by
    simpa using square_twist I hL hA 1
  rw [sq hh,sq (realAdd hh hh),pair_value,surfAdd I realZero hh hh (realAdd hh hh),
    I.pair_comm 0 H (H+H),surfAdd I realZero hh hh hh,surfAdd I realZero hh hh hA] at hl
  linarith

theorem Mobile.nonneg [IsAlgClosed k] (h : Mobile H s) (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (I : IntersectionForm X 2) (D : Divisor X) :
    0 ≤ I.pair D H H := by
  obtain ⟨L,hL,he,hpencil⟩ := h.pencil hx
  have hs := pencilSquare hx hp I hL hpencil
  have hH := realCartier h.cartier
  have hL' := realCartier hL
  rw [surfLinEq hx hp I realZero hL' hH hL' he,I.pair_comm,
    surfLinEq hx hp I realZero hL' hH hH he] at hs
  have hf : I.pair D H H = I.pair 0 H H := by
    unfold IntersectionForm.pair
    congr 1
    funext j
    fin_cases j <;> rfl
  rwa [hf]

end BCHM.BB.Centres
end
