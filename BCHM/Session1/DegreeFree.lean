module

public import BCHM.Session1.AmpleTwist
public import BCHM.Session1.DegreeFrame
public import BCHM.Session1.DegreeBound
import BCHM.Session1.JetLength
import BCHM.Session5.AmpleSums
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Base point free linear systems and the auxiliary ample twist on the source. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1.Degree
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y U : Variety k}
  {π : X.S ⟶ U.S} {D H : Divisor X} {G : Divisor Y}
  {f : Y.S ⟶ X.S} {e : X.F →+* Y.F}

structure Free (D : Divisor X) (A : Submodule k X.F) : Prop where
  cartier : Cartier D
  fg : A.FG
  sub : A ≤ sections D 1
  generates : ∀ x, ∃ t ∈ A, GeneratesAt D 1 t x

lemma pull_free [Algebra X.F Y.F] [IsScalarTower k X.F Y.F]
    (he : Compatible f (algebraMap X.F Y.F)) (hx : IsNormal X.S) (h : RestrictsCartier f D G)
    {A : Submodule k X.F} (ha : Generating D A) :
    ∃ c : Y.F, c ≠ 0 ∧ Free G (liftSpace c A) := by
  obtain ⟨c,hc,ht,hg⟩ := he.sections hx h
  refine ⟨c,hc,h.2.1,liftSpace_fg _ ha.fg,?_,?_⟩
  · intro z hz
    obtain ⟨t,ht',rfl⟩ := mem_liftSpace.mp hz
    exact Submodule.subset_span (ht _ (section_span_mem hx _ _ (ha.sub ht')))
  · intro y
    obtain ⟨t,ht,ht'⟩ := ha.generates (f y)
    exact ⟨_,mem_liftSpace.mpr ⟨t,ht,rfl⟩,hg _ _ ht'⟩

variable {A B : Submodule k X.F}

lemma Free.pow (h : Free D A) {p : ℕ} (hp : 0 < p) : Free (p • D) (A^p) := by
  induction p,hp using Nat.le_induction with
  | base => simpa using h
  | succ p _ ih =>
    rw [succ_nsmul,pow_succ]
    refine ⟨cartier_add ih.cartier h.cartier,ih.fg.mul h.fg,
      (Submodule.smul_mono ih.sub h.sub).trans (sections_add _ _),?_⟩
    intro x
    obtain ⟨s,hs,hs',V,hv,hv'⟩ := ih.generates x
    obtain ⟨t,ht,ht',W,hw,hw'⟩ := h.generates x
    refine ⟨s*t, Submodule.mul_mem_mul hs ht,mul_ne_zero hs' ht',V ⊓ W,⟨hv,hw⟩,fun P hp => ?_⟩
    rw [ord,Scheme.ord_mul hs' ht',Int.cast_add,Finsupp.add_apply]
    change (ord P s : ℝ) + (ord P t : ℝ) + _ = _
    linarith [hv' P hp.1,hw' P hp.2]

lemma Free.mul (h : Free D A) (g : Generating H B) : Generating (D+H) (A*B) := by
  refine ⟨h.fg.mul g.fg,(Submodule.smul_mono h.sub g.sub).trans (sections_add _ _),?_,?_⟩
  · intro x
    obtain ⟨s,hs,hs',V,hv,hv'⟩ := h.generates x
    obtain ⟨t,ht,ht',W,hw,hw'⟩ := g.generates x
    refine ⟨s*t, Submodule.mul_mem_mul hs ht,mul_ne_zero hs' ht',V ⊓ W,⟨hv,hw⟩,fun P hp => ?_⟩
    rw [ord,Scheme.ord_mul hs' ht',Int.cast_add,Finsupp.add_apply]
    change (ord P s : ℝ) + (ord P t : ℝ) + _ = _
    linarith [hv' P hp.1,hw' P hp.2]
  · intro n y
    obtain ⟨c,w,hw,hy⟩ := g.clears y
    obtain ⟨t,ht,ht',_⟩ := h.generates (genericPoint X.S)
    refine ⟨c,t^c*w,mul_ne_zero (pow_ne_zero _ ht') hw,fun i => ?_⟩
    rw [mul_assoc,mul_pow]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow A ht c) (hy i)

lemma Free.add_ample (h : Free D A) (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hh : IntegralAmple π H) : IntegralAmple π (D+H) := by
  have hc := cartier_add h.cartier hh.1
  refine ⟨hc,ampleOfCartier ⟨hc,?_⟩⟩
  obtain ⟨r,hr,ha⟩ := Session5.ampleMultiple
    (Session5.ratOfQC ⟨1,one_pos,by simpa using hh.1⟩) hh.2
  obtain ⟨a,ha',hs⟩ := BB.affinePower hu ha
  have : Subsingleton U.S := U.toSpec.homeomorph.injective.subsingleton
  intro V x hxV
  obtain ⟨t,ht,ht0,W,hw,hw'⟩ := h.generates x
  have ht' := section_span_mem hx D _ (h.sub ht)
  obtain ⟨Z,hz,hzw,hc⟩ := eventual_chart hx (restrict_zero (𝟙 X.S)).1 hs x hw
  obtain ⟨m,hm,s,hs⟩ := ((eventually_gt_atTop 0).and hc).exists
  let n := m*a*r
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos hm ha') hr
  rw [zero_add,← mul_smul,← mul_smul] at hs
  obtain ⟨hs,hs',ha,he⟩ : BB.Chart (n • H) s Z := hs
  have ht0' := pow_ne_zero n ht0
  have hp (P : Prime X) :
      (ord P (t^n*s) : ℝ) + n * (D+H) P =
        n * ((ord P t : ℝ) + (↑(1:ℕ) : ℝ) * D P) +
          ((ord P s : ℝ) + (↑(1:ℕ) : ℝ) * (n • H) P) := by
    rw [ord,ord,ord,Scheme.ord_mul ht0' hs,Scheme.ord_pow,Int.cast_add,
      Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul]
    push_cast
    ring
  have hsP (P) := (unroundedSectionTest _ _ _ _ hs).mp hs' P trivial
  have htP (P) := mul_nonneg (Nat.cast_nonneg n)
    ((unroundedSectionTest _ _ _ _ ht0).mp ht' P trivial)
  refine ⟨n,_,Z,hn,(unroundedSectionTest _ _ _ _ (mul_ne_zero ht0' hs)).mpr
    (fun P _ => by rw [hp]; exact add_nonneg (htP P) (hsP P)),hz,ha,fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨_,L,hl,hl'⟩ := (he y).mp hy
    refine ⟨by rwa [Subsingleton.elim (π y) (π x)],mul_ne_zero ht0' hs,L ⊓ W,⟨hl,hzw hy⟩,?_⟩
    intro P hP
    rw [hp,hl' P hP.1,hw' P hP.2,mul_zero,add_zero]
  · rintro ⟨_,_,L,hl,hl'⟩
    refine (he y).mpr ⟨hs,L,hl,fun P hP => ?_⟩
    exact ((add_eq_zero_iff_of_nonneg (htP P) (hsP P)).mp ((hp P).symm.trans (hl' P hP))).2

end BCHM.Session1.Degree
end
