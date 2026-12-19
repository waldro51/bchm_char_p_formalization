module
public import BCHM.Session2.FloorUnit
import BCHM.Session2.AdjunctionPerturb
import BCHM.Session2.ResolutionStalk
import BCHM.Session2.TraceParameters
import Mathlib.Tactic.Linarith

/-! The restricted canonical section has multiplicity one. A positive
coefficient on either target comes from the unique prime over the old
crossing. At this prime both shifts vanish and the section has integral
order, so the log-canonical bound gives the multiplicity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {L M : Prime X} {C : Crossing D} {p : ℕ} {i j : ℤ} {f : X.F}

theorem restrictionOff {J : Divisor X} {G : Divisor Y} (hx : IsNormal X.S)
    (ν : Normalization L Y) (Q : Prime Y) (h : Restriction ν.ι J G)
    (ha : ν.ι Q.val ∉ support J) : G Q = 0 := by
  obtain ⟨m,hm,_,_,hr⟩ := h
  obtain ⟨t,s,⟨V,hv,ht,he⟩,hs,_,ho⟩ := hr Q
  obtain ⟨u,hu,_,hu'⟩ := unit hx ν Q ht (by
    intro R hR
    have hz : J R = 0 := by
      by_contra hne
      exact ha (Set.mem_iUnion₂.mpr ⟨R,Finsupp.mem_support_iff.mpr hne,
        specializes_iff_mem_closure.mp hR⟩)
    have h' := he R (hR.mem_open V.isOpen hv)
    simpa [hz] using h'.symm)
  rw [restrictUnique hs hu,hu',Int.cast_zero] at ho
  exact (mul_eq_zero.mp ho).resolve_left (Nat.cast_pos.mpr hm).ne'

namespace Base.Result
variable [IsAlgClosed k] {B : Base C L} (R : B.Result p M i j f)

structure Axis where
  P : Prime R.T.T
  E : Prime R.T.V
  Q : Prime B.N.T
  target : R.T.π.f E.val = P.val
  source : R.T.r.f E.val = Q.val
  cut : B.N.ν Q.val = C.x

theorem axis (hc : Retained C) (hcut : L.locus ∩ M.locus = closure {C.x}) :
    Nonempty R.Axis := by
  obtain ⟨Q,hq⟩ := B.oldPoint hc hcut
  obtain ⟨E,he,_⟩ := R.T.r.primeOver B.N.normal Q
  have hu : B.v (R.T.τ.f (R.T.π.f E.val)) = D.f.f C.x := by
    have ee : R.T.r.f ≫ B.N.ν ≫ D.f.f = R.T.π.f ≫ R.T.τ.f ≫ B.v :=
      (B.side R.T R.Q R.Λ R.I).comm
    change (R.T.π.f ≫ R.T.τ.f ≫ B.v) E.val = _
    rw [← ee,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,he,hq]
  have ht := Resolution.coheight_one R.T.τ B.normal _ (B.overCut _ hc hu)
  exact ⟨⟨⟨_,ht⟩,E,Q,rfl,he,hq⟩⟩

variable {R} (U : R.Axis)

theorem Axis.over : B.v (R.T.τ.f U.P.val) = D.f.f C.x := by
  have hc : R.T.r.f ≫ B.N.ν ≫ D.f.f = R.T.π.f ≫ R.T.τ.f ≫ B.v :=
    (B.side R.T R.Q R.Λ R.I).comm
  rw [← U.target]
  change (R.T.π.f ≫ R.T.τ.f ≫ B.v) U.E.val = _
  rw [← hc,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,U.source,U.cut]

theorem Axis.zero (hc : Retained C) : R.T.H U.P = 0 ∧ R.Q U.P = 0 :=
  weightsZero R.valid hc U.P U.Q U.E U.target U.source U.cut

theorem Axis.error (hc : Retained C) : R.T.F U.E = 0 := by
  obtain ⟨P₀,P₁,H,hr,hp,hh,hf⟩ := R.T.graph
  have hv : P₀ U.Q = 0 := restrictionOff D.dlt.1.2.1.1 B.N.comparison U.Q hr
    (by change B.N.ν U.Q.val ∉ support C.P;rw [U.cut];exact C.avoids.1)
  rw [hf,Finsupp.sub_apply,hp.pushesTo B.N.normal R.T.normalV U.Q U.E U.source,
    hh.pushesTo R.T.normal R.T.normalV U.P U.E U.target,hv,(U.zero hc).1,sub_zero]

theorem Axis.one (hc : Retained C) (hcut : L.locus ∩ M.locus = closure {C.x}) :
    R.G U.P = 1 ∧ R.Λ U.P = 0 := by
  obtain ⟨_,A,V,Y',hA,hV,hY,heq,_⟩ := R.shifted
  have he : A U.Q = R.G U.P := by
    have he := hY.pushesTo R.T.normal R.T.normalV U.P U.E U.target
    rwa [heq,Finsupp.sub_apply,Finsupp.smul_apply,U.error hc,smul_zero,sub_zero,
      hV.pushesTo B.N.normal R.T.normalV U.Q U.E U.source] at he
  have hpos : 0 < R.G U.P := by
    rw [← he]
    apply (Adjunction.meetsRestriction B.N.comparison D.dlt.1.2.1.1 hA
      (primeEffective _) U.Q).2.mpr
    have hx : C.x ∈ L.locus ∩ M.locus := hcut.symm ▸ subset_closure (Set.mem_singleton _)
    refine Set.mem_iUnion₂.mpr ⟨M,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor]),?_⟩
    change B.N.ν U.Q.val ∈ M.locus
    rw [U.cut];exact hx.2
  obtain ⟨s,_,hs⟩ := R.sectionEq
  let S := B.side R.T R.Q R.Λ R.I
  have hweight : S.weight i j U.P = 0 := by
    have h₁ : S.H U.P = 0 := (U.zero hc).1
    have h₂ : S.Q U.P = 0 := (U.zero hc).2
    simp [Side.weight,h₁,h₂]
  have hval : R.G U.P = (ord U.P (S.field s) : ℝ) := by
    have h : (R.G-S.weight i j) U.P = _ := hs.2 U.P
    rwa [Finsupp.sub_apply,hweight,sub_zero] at h
  have hge : 1 ≤ R.G U.P := by
    rw [hval] at hpos ⊢
    exact_mod_cast (Int.add_one_le_of_lt (show 0 < ord U.P (S.field s) by exact_mod_cast hpos))
  have hle := R.graph.lc.2.bound U.P
  rw [Finsupp.add_apply] at hle
  have hnn : 0 ≤ R.Λ U.P := R.valid.2.2.2.2.1.2.1 U.P
  constructor <;> linarith

theorem Axis.unique (hc : Retained C) (hin : Function.Injective B.N.ν)
    (hcut : L.locus ∩ M.locus = closure {C.x}) (P : Prime R.T.T) (hP : 0 < R.G P) :
    P = U.P := by
  obtain ⟨hs,ht⟩ := R.center P hP hcut
  have hw : B.v (R.T.τ.f P.val) = D.f.f C.x := by
    by_contra hne
    have hlt := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hs)
      (fun h => hne ((Scheme.le_iff_specializes.mp h).antisymm hs).eq)
    have hh := (Order.coheight_add_one_le hlt).trans ht
    rw [show Order.coheight (D.f.f C.x) = 2 from hc] at hh
    norm_num at hh
  obtain ⟨E,he,_⟩ := R.T.π.primeOver R.T.normal P
  have heq (E : Prime R.T.V) : B.g.f (R.T.r.f E.val) = R.T.τ.f (R.T.π.f E.val) :=
    congrArg (fun m : R.T.V.S ⟶ B.U.S => m E.val) R.T.comm
  have hv : D.f.f (B.N.ν (R.T.r.f E.val)) = D.f.f C.x := by
    change (B.N.ν ≫ D.f.f) (R.T.r.f E.val) = _
    rw [B.comm,Scheme.Hom.comp_apply,heq,he,hw]
  have hx : R.T.r.f E.val = U.Q.val := hin (by
    rw [U.cut];exact smallInjective D _ _ (by rw [hv];exact le_of_eq hc) hv)
  have hu : R.T.τ.f U.P.val = R.T.τ.f P.val := by
    rw [← he,← U.target,← heq,← heq,U.source,hx]
  exact (R.T.τ.primeOver B.normal ⟨_,B.overCut _ hc hw⟩).unique rfl hu

theorem Axis.divisor (hc : Retained C) (hin : Function.Injective B.N.ν)
    (hcut : L.locus ∩ M.locus = closure {C.x}) : R.G = U.P.divisor := by
  ext P
  by_cases h : U.P = P
  · subst P
    simpa [Prime.divisor] using (U.one hc hcut).1
  have hz := le_antisymm (le_of_not_gt (fun hp => h (U.unique hc hin hcut P hp).symm))
    (R.effective P)
  simpa [Prime.divisor,h] using hz

end Base.Result
end BCHM.Comparison.FloorInput
end
