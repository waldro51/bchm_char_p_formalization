module
import BCHM.Session3.GStepsSupport

public import BCHM.Session2.WallPolar
public import BCHM.Session2.WallImage
import BCHM.Session2.LocalOrders
import BCHM.Adjunction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Transport of local sections through the first affine chart in
codimension two. The old small modification is an isomorphism there. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R : FanModel F W} {p : Modification R.Y X}
  {B : View R i Y}

theorem oldPoint [IsAlgClosed k] (D : TwoFloors X W) (w : W.S) (hw : Order.coheight w ≤ 2) :
    ∃ x : X.S, Order.coheight x ≤ 2 ∧ ∀ v : X.S, D.f.f v ⤳ w → v ⤳ x := by
  obtain ⟨V,hwV,hi⟩ := smallIsoAt D.f D.dlt.1.2.1.1 D.contr.2.1 D.small w (.inl hw)
  obtain ⟨x,hx⟩ := Resolution.surjective D.f w
  have hxV : x ∈ D.f.f ⁻¹ᵁ V := by change D.f.f x ∈ V; rwa [hx]
  let a : (D.f.f ⁻¹ᵁ V).toScheme := ⟨x,hxV⟩
  have he : V.ι ((D.f.f ∣_ V) a) = w := by
    rw [← Scheme.Hom.comp_apply,morphismRestrict_ι,Scheme.Hom.comp_apply];exact hx
  refine ⟨x,?_,?_⟩
  · have h' := hw
    rw [← he,coheight_eq_of_isOpenImmersion V.ι,
      coheight_eq_of_isOpenImmersion (D.f.f ∣_ V)] at h'
    exact (coheight_eq_of_isOpenImmersion (D.f.f ⁻¹ᵁ V).ι (x := a)).le.trans h'
  intro v hv
  have := isProper_of_isProjectiveMorphism _ D.f.projective.1
  have h : w ∈ D.f.f '' closure ({v} : Set X.S) := by
    rw [← D.f.f.isClosedMap.closure_image_eq_of_continuous D.f.f.continuous,Set.image_singleton]
    exact hv.mem_closure
  obtain ⟨z,hz,hz'⟩ := h
  have hzV : z ∈ D.f.f ⁻¹ᵁ V := by change D.f.f z ∈ V; rwa [hz']
  let b : (D.f.f ⁻¹ᵁ V).toScheme := ⟨z,hzV⟩
  have hz'' : z = x := by
    have he' : V.ι ((D.f.f ∣_ V) b) = w := by
      rw [← Scheme.Hom.comp_apply,morphismRestrict_ι,Scheme.Hom.comp_apply]; exact hz'
    have h' : b = a := (D.f.f ∣_ V).isOpenEmbedding.injective
      (V.ι.isOpenEmbedding.injective (he'.trans he.symm))
    exact congrArg (D.f.f ⁻¹ᵁ V).ι h'
  exact specializes_iff_mem_closure.mpr (hz'' ▸ hz)

theorem transport [IsAlgClosed k] (A : Polar B C) (a : InitialMap C R p) (hi : i.val = 0)
    (y : Y.S) (hy : Order.coheight (B.π y) ≤ 2) (he : B.E.val ⤳ y) :
    ∃ x : X.S, Order.coheight x ≤ 2 ∧ D.S.val ⤳ x ∧ ∀ (n : ℕ) (f : X.F),
      Local (n • C.P) x f → Local (n • A.P) y (B.move D f) := by
  obtain ⟨x,hx,h⟩ := oldPoint D (B.π y) hy
  have hc (L : Prime Y) (hl : L.val ⤳ y) (P : Prime R.Y)
      (hp : R.f.f P.val = B.π L.val) : p.f P.val ⤳ x := by
    apply h
    rw [← Scheme.Hom.comp_apply,a.comm,hp]
    exact hl.map B.π.continuous
  have hs : D.S.val ⤳ x := by
    obtain ⟨L,hL,_,hl,_⟩ := B.forth (R.E i.castSucc) (fun _ he => .inl (R.distinct he))
    rw [← a.zero,← show i.castSucc = 0 from Fin.ext hi]
    exact hc L (by rw [← hL.mp rfl]; exact he) _ hl
  refine ⟨x,hx,hs,fun n f hf => ?_⟩
  rcases hf with rfl|hf
  · exact .inl (map_zero _)
  refine .inr fun L hl => ?_
  by_cases hi' : B.E = L
  · subst L
    rw [B.leftValue a,show i.castSucc = 0 from Fin.ext hi,ord,
      Resolution.ord_pull p D.dlt.1.2.1.1 _ (by rw [a.zero,D.S.property]),a.zero]
    have hP : C.P D.S = 0 := by
      have hcross : C.x ∈ D.S.locus ∩ D.A.locus := by rw [C.cut];exact subset_closure rfl
      exact by_contra fun h => C.avoids.1 ((specializes_iff_mem_closure.mpr hcross.1).mem_closed
        (Graphs.support_closed C.P) (Graphs.support_of_coeff h))
    simpa only [Finsupp.smul_apply,hP,(A.avoids a).1,ord] using hf D.S hs
  by_cases hn : B.N = L
  · subst L
    obtain ⟨Q,_,hQ,hq,_⟩ := B.forth (R.E i.succ) (fun _ he => .inr (R.distinct he))
    have hq' := hc Q (by rw [← hQ.mp rfl]; exact hl) _ hq
    have hcut : C.x ⤳ x := by
      by_cases hj : i.succ = Fin.last m
      · rw [hj,a.last] at hq'
        exact specializes_iff_mem_closure.mpr (by rw [← C.cut]; exact ⟨hs.mem_closure,hq'.mem_closure⟩)
      rwa [a.interior i.succ (by simp) hj] at hq'
    have hx' : C.x = x := by
      by_contra hne
      have hlt := Order.coheight_add_one_le (show x < C.x from
        lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hcut,fun h' =>
          hne (hcut.antisymm (Scheme.le_iff_specializes.mp h')).eq⟩)
      rw [C.codim] at hlt
      norm_num at hlt
      exact (show (3 : ℕ∞) ≤ 2 from hlt.trans hx).not_gt (by decide)
    have hreg : Local 0 (p.f (R.E i.succ).val) f := by
      refine .inr fun P hp => ?_
      have hp' := hp.trans (a.specializes i.succ)
      have hz : C.P P = 0 := by_contra fun h => C.avoids.1
        (hp'.mem_closed (Graphs.support_closed C.P) (Graphs.support_of_coeff h))
      simpa [hz] using hf P (hx' ▸ hp')
    obtain ⟨u,hu⟩ := regOfLocal D.dlt.1.2.1.1 hreg
    rw [B.rightValue a,Finsupp.smul_apply,(A.avoids a).2.2.1,smul_zero,add_zero,← hu]
    exact p.pull_germ_nonneg _ (specializes_refl _) u
  obtain ⟨P,hS,hA,hc,hP⟩ := B.oldCenter a L hi' hn
  rw [hP,Finsupp.smul_apply,(A.old a hi' hn hS hA hP).1]
  simpa only [Finsupp.smul_apply] using hf P (h _ (by rw [hc]; exact hl.map B.π.continuous))

end BCHM.Comparison.WallChart
end
