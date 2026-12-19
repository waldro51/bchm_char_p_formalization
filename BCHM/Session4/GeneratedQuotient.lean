module

public import BCHM.Session4.QuotientTwist
public import BCHM.Session5.DesGenerated
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] {Y W U : Variety k} {v : Y.S ⟶ U.S}
    {g : W.S ⟶ Y.S} {P : Divisor Y} {G : Divisor W}

/-- A Cartier restriction of a generated divisor is generated. Follow the
zero divisor of a generator so that the support on the source is exact. -/
theorem generatedOverAffine (hu : IsAffine U.S) (hy : IsNormal Y.S) (hw : IsNormal W.S)
    (hs : Function.Surjective g) (h : Generated v P) (hr : RestrictsCartier g P G) :
    Generated (g ≫ v) G := by
  refine ⟨hr.2.1,fun _ w _ => ?_⟩
  obtain ⟨s,hsec,hs0,V,hV,hgen⟩ := h.2 ⟨⊤,isAffineOpen_top U.S⟩ (g w) trivial
  obtain ⟨A,hA,_⟩ := principalExists (X := Y) s hs0
  have he : 0 ≤ P+A := by
    intro Q
    have hQ := (unroundedSectionTest _ _ _ _ hs0).mp hsec Q trivial
    rw [Finsupp.zero_apply,Finsupp.add_apply,hA.2]
    simpa only [Nat.cast_one,one_mul,add_comm] using hQ
  have hout : g w ∉ support (P+A) := by
    intro hmem
    obtain ⟨Q,hQ,hw'⟩ := Set.mem_iUnion₂.mp hmem
    have hv : Q.val ∈ V := (specializes_iff_mem_closure.mpr hw').mem_open V.isOpen hV
    apply Finsupp.mem_support_iff.mp hQ
    rw [Finsupp.add_apply,hA.2]
    simpa only [Nat.cast_one,one_mul,add_comm] using hgen Q hv
  have hη : g (genericPoint W.S) ∉ support (P+A) := fun he =>
    hout (((genericPoint_specializes w).map g.continuous).mem_closed (isClosedDivisorSupport _) he)
  obtain ⟨E,hE,hpos,hsupp⟩ := restrictEffectiveCartier hw hy
    (cartier_add hr.1 (cartierPrincipal hA)) he hη
  have hh := restrict_add hr (restrictPrincipalZero hA g)
  rw [add_zero] at hh
  have hd := restrict_add hE (restrict_neg hh)
  rw [← sub_eq_add_neg,sub_self,← sub_eq_add_neg] at hd
  obtain ⟨r,hR⟩ := restrict_principal hy hd
  have heq (Q : Prime W) : (ord Q r : ℝ) + ((1 : ℕ) : ℝ) * G Q = E Q := by
    rw [← hR.2,Finsupp.sub_apply,Nat.cast_one,one_mul,sub_add_cancel]
  let O : W.S.Opens := ⟨(support E)ᶜ,(isClosedDivisorSupport E).isOpen_compl⟩
  have hO : w ∈ O := by change w ∉ support E; rw [hsupp]; exact hout
  refine ⟨r,(unroundedSectionTest _ _ _ _ hR.1).mpr (fun Q _ => by rw [heq]; exact hpos Q),
    hR.1,O,hO,fun Q hQ => ?_⟩
  rw [heq]
  by_contra hne
  exact hQ (Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr hne,
    subset_closure (Set.mem_singleton Q.val)⟩)

theorem QPull.semiample (h : QPull g G P) (hu : IsAffine U.S) (hy : IsNormal Y.S)
    (hw : IsNormal W.S) (hs : Function.Surjective g)
    (hp : SemiampleQ v P) : SemiampleQ (g ≫ v) G := by
  obtain ⟨n,hn,hr⟩ := h.exact
  obtain ⟨m,hm,hP⟩ := hp
  refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
  rw [mul_smul]
  refine generatedOverAffine hu hy hw hs ?_ (restrict_nat hr m)
  rw [smul_comm]
  exact NV.generatedNat hP n

end BCHM.BPF
end
end
