module

public import BCHM.Session4.Lengths
public import BCHM.Session4.ExPullback
public import BCHM.Session5.MovCovers
public import BCHM.BasePointFreeStages
public import BCHM.Session4.StageRestrict
public import BCHM.Session2.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open BPF NV Session1
variable {k : Type u} [Field k] {X Y W U : Variety k}
  {π : X.S ⟶ U.S} {L : Divisor X}

/-- On a fixed model the orders of a divisor are uniformly bounded by
a multiple of any effective divisor containing its support. -/
theorem orderBound {D G : Divisor X} (hg : 0 ≤ G) (hs : support D ⊆ support G) :
    ∃ n : ℕ, 0 < n ∧ D ≤ n • G := by
  have pos (P : Prime X) (hP : P ∈ D.support) : 0 < G P := by
    have hmem : P.val ∈ support D := Set.mem_iUnion₂.mpr ⟨P,hP,subset_closure rfl⟩
    obtain ⟨Q,hQ,hPQ⟩ := Set.mem_iUnion₂.mp (hs hmem)
    have hle : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hPQ)
    have he : P = Q := by
      by_contra hne
      have ht := lt_of_le_not_ge hle (fun hge => hne (Subtype.ext
        ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq))
      have := Order.coheight_strictAnti ht (show Order.coheight Q.val < ⊤ by simp [Q.property])
      rw [Q.property,P.property] at this
      exact lt_irrefl _ this
    rw [he]
    exact lt_of_le_of_ne (hg Q) (Finsupp.mem_support_iff.mp hQ).symm
  obtain ⟨n,hn⟩ := exists_nat_gt (∑ P ∈ D.support, |D P / G P|)
  refine ⟨n,Nat.cast_pos (α := ℝ) |>.mp ((Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans_lt hn),?_⟩
  intro P
  by_cases hP : P ∈ D.support
  · rw [Finsupp.smul_apply,nsmul_eq_mul,mul_comm]
    exact (div_le_iff₀' (pos P hP)).mp ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun Q => |D Q / G Q|) (fun _ _ => abs_nonneg _) hP).trans hn.le))
  · rw [Finsupp.notMem_support_iff.mp hP]
    exact nsmul_nonneg hg n P

theorem supportNsmul {D : Divisor X} {n : ℕ} (hn : 0 < n) :
    support (n • D) = support D := by
  have he : (n • D).support = D.support := by
    ext P
    simp [Finsupp.mem_support_iff,nsmul_eq_mul,hn.ne']
  unfold support
  rw [he]

variable [IsAlgClosed k]

theorem mapScale (hw : IsNormal W.S) (hx : IsNormal X.S) (C : Curve W)
    {f : C.T.S ⟶ X.S} (hf : f ≫ X.toSpec = C.T.toSpec)
    {D : Divisor X} (hd : RCartier D) (n : ℕ) :
    mapDeg C f (n • D) = n * mapDeg C f D := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  by_cases h : ∃ x y, f x ≠ f y
  · let B : Curve X := ⟨C.T,C.normal,C.dim,C.proper,f,hf,h⟩
    exact degree_smul hx B hd _
  push Not at h
  unfold mapDeg
  rw [mapDegConst hw C h (realSmul hd _),mapDegConst hw C h hd,csInf_singleton,mul_zero]

theorem mapQPull (hw : IsNormal W.S) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (C : Curve W) {f : C.T.S ⟶ X.S} (hf : f ≫ X.toSpec = C.T.toSpec)
    {g : X.S ⟶ Y.S} (hg : g ≫ Y.toSpec = X.toSpec) {D : Divisor X} {P : Divisor Y}
    (hd : RCartier D) (hp : RCartier P) (h : QPull g D P) :
    mapDeg C f D = mapDeg C (f ≫ g) P := by
  obtain ⟨m,G,hm,hG,s,hs⟩ := h
  apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 by positivity)
  rw [← mapScale hw hx C hf hd,← mapScale hw hy C (by rw [Category.assoc,hg,hf]) hp]
  have he : Restricts g (m • P) G :=
    ⟨1,fun _ => 1,fun _ => m • P,fun _ => G,fun _ => hG,by simp,by simp⟩
  rw [← mapDegRestriction hw hx hy C hf hg he]
  have hmd : RCartier (m • D) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact realSmul hd _
  by_cases h : ∃ x y, f x ≠ f y
  · let B : Curve X := ⟨C.T,C.normal,C.dim,C.proper,f,hf,h⟩
    have hh := degreePrincipal hx B hs
    rw [degreeSub hx B hmd (realCartier hG.2.1)] at hh
    exact sub_eq_zero.mp hh
  push Not at h
  unfold mapDeg
  rw [mapDegConst hw C h hmd,mapDegConst hw C h (realCartier hG.2.1)]

theorem nefMapBound (hw : IsNormal W.S) (hx : IsNormal X.S)
    (C : Curve W) {f : C.T.S ⟶ X.S} (hf : f ≫ X.toSpec = C.T.toSpec)
    (hp : ProjectiveOver π) (hv : ∀ x y, π (f x) = π (f y))
    {D H : Divisor X} (hd : RCartier D) (hh : RCartier H)
    {n : ℕ} (hn : Nef π (n • D - H)) :
    mapDeg C f H ≤ n * mapDeg C f D := by
  rw [← mapScale hw hx C hf hd]
  have hmd : RCartier (n • D) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact realSmul hd _
  by_cases h : ∃ x y, f x ≠ f y
  · let B : Curve X := ⟨C.T,C.normal,C.dim,C.proper,f,hf,h⟩
    have hv' := (nefCurveCriterion _ hp hx _ hn.1).mp hn B hv
    rw [degreeSub hx B hmd hh] at hv'
    exact sub_nonneg.mp hv'
  push Not at h
  unfold mapDeg
  rw [mapDegConst hw C h hmd,mapDegConst hw C h hh]

/-- The two restrictions have the same support. A multisection outside
this support tests their order inequality. -/
theorem effectiveOrderDegree (hw : IsNormal W.S) {D G : Divisor W}
    (hD : Cartier D) (hG : Cartier G) (hs : support D ⊆ support G)
    {n : ℕ} (hn : D ≤ n • G) (C : Curve W) (hc : ¬ Set.range C.f ⊆ support G) :
    degree C D ≤ n * degree C G := by
  have hsub : Cartier (n • G - D) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using
      Comparison.cartierAdd (Comparison.cartierNat hG n) (Comparison.cartierInt hD (-1))
  have hsu : support (n • G - D) ⊆ support G := by
    rintro x hx
    obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
    by_cases hz : G P = 0
    · apply hs
      exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr (fun he =>
        Finsupp.mem_support_iff.mp hP (by simp [hz,he])),hx⟩
    exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hz,hx⟩
  have h := (degreeEffectiveOnCurve hw C ⟨1,one_pos,by simpa using hsub⟩ (sub_nonneg.mpr hn)
    (fun hl => hc (hl.trans hsu))).1
  rw [degreeSub hw C (realCartier (Comparison.cartierNat hG n)) (realCartier hD),
    ← Nat.cast_smul_eq_nsmul ℝ,degree_smul hw C (realCartier hG)] at h
  exact sub_nonneg.mp h

end BCHM.Session4
end
end
