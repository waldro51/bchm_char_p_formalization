module

public import BCHM.Session2.ResolutionNormalLift
public import BCHM.Session2.ResolutionSystems
import BCHM.Session2.DilutionChoice
import BCHM.Session1.BBSections
import BCHM.Session3.Projective
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Descent of the three final generation assertions. A single
section through a finite fibre is chosen in the complete linear system
on the normalization. Codimension-one tests then descend to the base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.NormalFan
open Resolution
variable {k : Type u} [Field k] {X Y Z W : Variety k} {m : ℕ}
    {F : Fan m} {T U : FanModel F W} {i : Fin m}


namespace Mark
attribute [local instance] Variety.scalars
variable {a : Modification Y X} (R : Mark a)

include R in
theorem detectsUnits (hy : IsNormal Y.S) : Systems.DetectsUnits X := by
  intro V x hx v t hv ht he
  obtain ⟨y,rfl⟩ := Resolution.surjective a x
  obtain ⟨u,hu,hu'⟩ := Session3.ChartDivisor.germ_unit_of_order_zero hy
    (V := a.f ⁻¹ᵁ V) (x := y) hx (a.pull t) ((map_ne_zero_iff _ a.pull.injective).mpr ht)
    (fun P hp => by rw [R.order];exact he _ (by rw [← R.place];exact hp))
  have heq : a.f.stalkMap y v = u :=
    IsFractionRing.injective _ Y.S.functionField (by rw [a.pull_stalk,hv,hu'])
  exact isUnit_of_map_unit (a.f.stalkMap y).hom _ (heq.symm ▸ hu)

theorem generate [IsAlgClosed k] [IsAffine W.S] (hy : IsNormal Y.S)
    {π : X.S ⟶ W.S} {D : Divisor X} (h : Generated (a.f ≫ π) (R.lift D)) (x : X.S) :
    ∃ s, IsSection D ⊤ 1 s ∧ GeneratesAt D 1 s x := by
  have := R.finite
  let S := (a.f.finite_preimage_singleton x).toFinset
  let V := BB.sectionSpace hy (R.lift D)
  obtain ⟨H,_,⟨s,hs,hp⟩,hS⟩ := Dilution.avoidFinite hy (R.lift D) h.1 V
    (fun _ ht => ht) (fun y => by
      obtain ⟨t,ht,hg⟩ := h.2 ⟨⊤,isAffineOpen_top _⟩ y trivial
      exact ⟨t,ht,hg⟩) S
  obtain ⟨t,rfl⟩ := a.pull.surjective s
  refine ⟨t,(R.section_iff (V := ⊤)).mp hs,R.descends fun y hyx => ?_⟩
  have hc : IsClosed (support H) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨hp.1,⟨_,hc.isOpen_compl⟩,hS y ((Set.Finite.mem_toFinset _).mpr hyx),fun P hP => ?_⟩
  have hz : H P = 0 := by
    by_contra hne
    exact hP (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hne,subset_closure rfl⟩)
  rw [← hp.2,Finsupp.sub_apply,hz,Nat.cast_one,one_mul,sub_add_cancel]

theorem semiample [IsAlgClosed k] [IsAffine W.S] (hy : IsNormal Y.S)
    {π : X.S ⟶ W.S} {D : Divisor X} (hc : QCartier D)
    (h : SemiampleQ (a.f ≫ π) (R.lift D)) :
    ∃ n : ℕ, 0 < n ∧ Cartier (n • D) ∧
      ∀ x : X.S, ∃ s, IsSection (n • D) ⊤ 1 s ∧ GeneratesAt D n s x := by
  obtain ⟨d,hd,hc⟩ := hc
  obtain ⟨n,hn,hg⟩ := h
  have he : n • R.lift D = R.lift (n • D) := by
    ext P
    simp only [Finsupp.smul_apply,R.coeff]
  rw [he] at hg
  refine ⟨n*d,Nat.mul_pos hn hd,by rw [mul_smul];exact cartierNat hc _,fun x => ?_⟩
  obtain ⟨s,hs,hs0,V,hx,hV⟩ := R.generate hy hg x
  refine ⟨s^d,(unroundedSectionTest _ _ _ _ (pow_ne_zero _ hs0)).mpr ?_,
    pow_ne_zero _ hs0,V,hx,fun P hP => ?_⟩
  · intro P _
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
      ((unroundedSectionTest _ _ _ _ hs0).mp hs P trivial)
    simp only [ord,Scheme.ord_pow,Finsupp.smul_apply,nsmul_eq_mul] at *
    push_cast at *
    linarith only [h]
  have h := hV P hP
  simp only [ord,Scheme.ord_pow,Finsupp.smul_apply,nsmul_eq_mul] at *
  push_cast at *
  linarith only [congrArg (fun x : ℝ => (d : ℝ) * x) h]

end Mark

private theorem generatedOn {n : ℕ} (D : Divisor X) (hn : 0 < n) (hc : Cartier (n • D))
    (hs : ∀ x : X.S, ∃ s, IsSection (n • D) ⊤ 1 s ∧ GeneratesAt D n s x) :
    GeneratedOn D (support D) := by
  choose s hg using hs
  choose A ha hb using fun x => (hg x).2.2
  have := X.compact
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (A x : Set X.S)) (fun x => (A x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,ha x⟩)
  let e := Fintype.equivFin S
  refine ⟨n,PUnit,fun _ => ⊤,_,fun _ j => s (e.symm j).val,hn,hc,
    fun _ _ => ⟨PUnit.unit,trivial⟩,fun _ j => ?_,fun _ x _ _ => ?_,
    fun _ _ _ _ _ _ _ => Or.inl (sub_self _)⟩
  · simpa [IsSection,nsmul_eq_mul] using (hg (e.symm j).val).1
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
  refine ⟨e ⟨y,hy⟩,?_⟩
  simp only [Equiv.symm_apply_apply]
  exact ⟨(hg y).2.1,A y,hxy,hb y⟩

theorem final [IsAlgClosed k] [IsAffine W.S] (L : Lift T U) (hy : IsNormal U.Y.S)
    (h : SemiampleQ U.f.f U.total) :
    Nef T.f.f T.total ∧ GeneratedOn T.total (support T.total) ∧
      SemiampleQ T.f.f T.total := by
  have hi : IntegralDiv T.total := by
    intro P
    choose n hn using fun i => primeIntegral (T.E i) P
    exact ⟨∑ i, ((F.v i).1 : ℤ) * n i,by
      simp [FanModel.total,Finset.sum_apply',nsmul_eq_mul,hn]⟩
  rw [← L.total,← L.base] at h
  obtain ⟨n,hn,hc,hg⟩ := L.R.semiample hy (T.fac _ hi) h
  refine ⟨Systems.nef_generated_of_unit (L.R.detectsUnits hy) _ T.total hn hc hg,
    generatedOn _ hn hc hg,n,hn,hc,fun V x _ => ?_⟩
  obtain ⟨s,hs,hg⟩ := hg x
  exact ⟨s,Or.imp_right (fun h P _ => h P trivial) hs,
    by simpa [GeneratesAt,nsmul_eq_mul] using hg⟩


end BCHM.Comparison.NormalFan
end
