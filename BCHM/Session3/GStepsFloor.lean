module

public import BCHM.Session3.GStepsFloorGlue
public import BCHM.Session3.GStepsNormalizeFloor
public import BCHM.Session4.DirRepresentative
public import BCHM.Session4.Rational
public import BCHM.Types.Induction
import BCHM.Session3.GStepsFloorExtension
import BCHM.Session4.ExRationalLC
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Restricting a support divisor to the normalized negative floor.
Only the base point free input takes a pair, of strictly smaller dimension.
Descent here uses one Frobenius power on the normalization, followed
by the affine Frobenius extension on each base chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session4 BPF
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
    {K B L : Divisor X} {p : ℕ} {π : X.S ⟶ U.S}

private theorem drop_other_floors (hπ : ProjectiveOver π) (hx : QFactorial X)
    (h : Dlt K B) (S : Prime X) (hs : B S = 1) (ha : Ample π (L-(K+B))) :
    ∃ C : Divisor X, C S = 0 ∧ (∀ P, C P ≠ 1) ∧ Dlt K (S.divisor+C) ∧
      Ample π (L-(K+(S.divisor+C))) := by
  let R := B-S.divisor
  have hR : 0 ≤ R := by
    intro P
    by_cases e : S = P
    · subst P; simp [R,Prime.divisor,hs]
    simpa [R,Prime.divisor,e] using (h.1.1 P)
  have heq : S.divisor+R = B := by simp [R]
  obtain ⟨δ,hδ,hopen⟩ := ampleOpen _ hπ h.1.2.1.1 (L-(K+B)) R ha (realCartierOfFactorial hx R)
  let t := min 1 (δ/2)
  have ht : 0 < t := lt_min one_pos (half_pos hδ)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hA := hopen t (by rw [abs_of_pos ht]; exact (min_le_right _ _).trans_lt (half_lt_self hδ))
  let C := R-t • R
  have hh : S.divisor+C = B-t • R := by rw [← heq]; unfold C; abel
  have hC : 0 ≤ C := by
    rw [show C = (1-t) • R by rw [sub_smul,one_smul]]
    exact smul_nonneg (sub_nonneg.mpr ht1) hR
  have hS : 0 ≤ S.divisor := by
    intro P
    by_cases e : S = P <;> simp [Prime.divisor,e]
  refine ⟨C,by simp [C,R,Prime.divisor,hs],?_,
    Directed.dlt_lower h (realCartierOfFactorial hx _) (add_nonneg hS hC)
      (by rw [hh]; exact sub_le_self _ (smul_nonneg ht.le hR)),?_⟩
  · intro P
    by_cases e : S = P
    · subst P; simp [C,R,Prime.divisor,hs]
    have hr : R P ≤ 1 := by simpa [R,Prime.divisor,e] using h.1.2.bound P
    have hm := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht1)
    rw [show C = (1-t) • R by rw [sub_smul,one_smul],Finsupp.smul_apply,smul_eq_mul]
    exact ne_of_lt (hm.trans_lt (by linarith))
  · rw [hh,show L-(K+(B-t • R)) = L-(K+B)+t • R by abel]
    exact hA

private theorem nef_of_ample_floor (hn : IsNormal X.S) (hπ : ProjectiveOver π)
    (ha : Ample π L) : Nef π L := by
  have hr := ampleReal ha
  refine (nefCurveCriterion π hπ hn L hr).mpr fun C hC => ?_
  have hval : 0 ≤ C.cls L := by
    by_cases hz : C.cls = 0
    · simp [hz]
    exact ((ampleConeCriterion π hπ hn _ hr).mp ha C.cls (curve_mem hC) hz).le
  simpa [Curve.cls,hr] using hval

private theorem ample_restriction (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    {f : Y.S ⟶ X.S} (hf : ProjectiveOver f) [IsAffineHom f] (hy : IsNormal Y.S)
    {D E : Divisor X} {G : Divisor Y} (hr : Restricts f D G)
    (hd : RCartier D) (hg : RCartier G) (he : RelLinEq π D E)
    (ha : Ample π E) : Ample (f ≫ π) G := by
  have hv : ProjectiveOver (f ≫ π) :=
    ⟨IsProjectiveMorphism.comp hf.1 hπ.1,by rw [Category.assoc,hπ.2,hf.2]⟩
  obtain ⟨F,hF,hamp⟩ := Directed.ample_finite hx hy f ha
  have hnum := numericalOfLinear π hπ hx _ _ he
  apply (ampleConeCriterion _ hv hy _ hg).mpr
  intro β hβ hne
  obtain ⟨α,hα,hpush⟩ := push_exists hx hy hf hβ
  rw [hpush _ _ hr,cone_eq hd (ampleReal ha) (fun C hC =>
    degree_eq hx hd (ampleReal ha) hnum hC) hα,← hpush _ _ hF]
  exact (ampleConeCriterion _ hv hy _ (ampleReal hamp)).mp hamp β hβ hne

private theorem nef_restriction (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    {f : Y.S ⟶ X.S} (hf : ProjectiveOver f) (hy : IsNormal Y.S)
    {m : ℕ} {A : Divisor Y} (hr : RestrictsCartier f (m • L) A)
    (hn : Nef π L) : Nef (f ≫ π) A := by
  have hv : ProjectiveOver (f ≫ π) :=
    ⟨IsProjectiveMorphism.comp hf.1 hπ.1,by rw [Category.assoc,hπ.2,hf.2]⟩
  have ha := realCartier hr.2.1
  have hd := realCartier hr.1
  have hres : Restricts f (m • L) A :=
    ⟨1,fun _ => 1,fun _ => m • L,fun _ => A,fun _ => hr,by simp,by simp⟩
  apply (nefCurveCriterion _ hv hy _ ha).mpr
  intro C hC
  obtain ⟨α,hα,hpush⟩ := push_exists hx hy hf (curve_mem hC)
  have hp : 0 ≤ α (m • L) := by
    refine cone_nonneg hd (fun T hT => ?_) hα
    rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx T hn.1]
    exact mul_nonneg (Nat.cast_nonneg _) ((nefCurveCriterion _ hπ hx _ hn.1).mp hn T hT)
  rw [← hpush _ _ hres] at hp
  simpa [Curve.cls,ha] using hp

private theorem normalized_margin [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (hπ : ProjectiveOver π) (hx : QFactorial X) (h : Dlt K B) (S : Prime X)
    (hs : B S = 1) (N : PrimeNormalization S) (hv : ProjectiveOver N.ν)
    (hn : Nef π L) (ha : Ample π (L-(K+B)))
    {m : ℕ} (hm : 0 < m) {A : Divisor N.T} (hr : RestrictsCartier N.ν (m • L) A) :
    ∃ F Θ : Divisor N.T, Margin (N.ν ≫ π) F Θ A := by
  obtain ⟨C,hC,hfloor,hD,hA⟩ := drop_other_floors hπ hx h S hs ha
  obtain ⟨F,Θ,hΘ,-⟩ := lcAdjunction hp hd K C hD.1 hC N
  obtain ⟨hdlt,-,-,hf⟩ := dltAdjunction hp hd K C hD hC hx N F Θ hΘ
  have hk := Directed.klt_empty_floor hp hdlt (fun Q hQ => by
    have hmem : Q.val ∈ FloorLocus Θ :=
      Set.mem_iUnion₂.mpr ⟨Q,hQ,subset_closure (Set.mem_singleton Q.val)⟩
    rw [hf] at hmem
    obtain ⟨P,hP,-⟩ := Set.mem_iUnion₂.mp hmem
    exact hfloor P hP)
  have hnX := h.1.2.1.1
  obtain ⟨_,K',⟨t,ht⟩,_,hres⟩ := hΘ
  let b := (m:ℝ)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hL : Restricts N.ν L (b • A) := by
    refine ⟨1,fun _ => b,fun _ => m • L,fun _ => A,fun _ => hr,?_,by simp⟩
    rw [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ]
    exact (inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne' : (m:ℝ) ≠ 0) L).symm
  have hsub : Restricts N.ν (L-(K'+S.divisor+C)) (b • A-(F+Θ)) := by
    simpa only [neg_one_smul,sub_eq_add_neg] using
      restrictLinear hL (restrictProper hnX hres) (-1)
  have hlin : RelLinEq π (L-(K'+S.divisor+C)) (L-(K+(S.divisor+C))) :=
    (RelLinEq.ofTwist (Session5.principalTwist ht π)).symm.congrDiff (by abel)
  have hclosed := N.closed
  have hfin := N.finite
  have : IsAffineHom N.ν := by unfold PrimeNormalization.ν; infer_instance
  have hamp := ample_restriction hπ hnX hv N.normal hsub
    (realCartierOfFactorial hx _) (realSub (realSmul (realCartier hr.2.1) b) hk.1.2.2) hlin hA
  have hvπ : ProjectiveOver (N.ν ≫ π) :=
    ⟨IsProjectiveMorphism.comp hv.1 hπ.1,by rw [Category.assoc,hπ.2,hv.2]⟩
  exact ⟨F,Θ,hk,⟨1,one_pos,by simpa using hr.2.1⟩,nef_restriction hπ hnX hv N.normal hr hn,
    b,hb,nef_of_ample_floor N.normal hvπ hamp,_,hamp,le_rfl⟩

private theorem support_floor_smul {ε : ℚ} (he : 0 < ε) (S : Prime X) :
    support ((ε:ℝ) • S.divisor) = S.locus := by
  ext x
  constructor
  · intro h
    obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp h
    have hSP : S = P := by
      by_contra e
      simp [Prime.divisor,e] at hP
    exact hSP.symm ▸ hx
  · intro hx
    exact Set.mem_iUnion₂.mpr ⟨S,by simp [Prime.divisor,he.ne'],hx⟩

/-- The dimension induction enters only at the normalization. It is enough
to have the base point free assertion there with an ample margin. -/
theorem generateFloorOfLower [CharP k p] (hp : p.Prime) (hd : InRange p X) (hx : QFactorial X)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B L : Divisor X)
    (h : Dlt K B) (S : Prime X) (hs : B S = 1) (hc : QCartier L) (hn : Nef π L)
    (ha : Ample π (L-(K+B))) (ε : ℚ) (he : 0 < ε)
    (hf : Ample π (L-(ε:ℝ) • S.divisor))
    (ih : ∀ {Y : Variety k} (v : Y.S ⟶ U.S), topologicalKrullDim Y.S < topologicalKrullDim X.S →
      InRange p Y → ProjectiveOver v → ∀ F Θ A : Divisor Y, Margin v F Θ A → SemiampleQ v A) :
    SemiampleQ π L := by
  let E := (ε:ℝ) • S.divisor
  have hE : QCartier E := by
    apply rationalCartierOfReal (realCartierOfFactorial hx E)
    intro P
    by_cases e : S = P
    · exact ⟨ε,by simp [E,Prime.divisor,e]⟩
    · exact ⟨0,by simp [E,Prime.divisor,e]⟩
  have hpos : 0 ≤ E := smul_nonneg (by exact_mod_cast he.le) (by
    intro P
    by_cases e : S = P <;> simp [Prime.divisor,e])
  refine FloorLifts.relative_extension h.1.2.1.1 hπ hc hn hE hpos hf S
    (support_floor_smul he S) ?_ (FloorLifts.affine_extension hp)
  obtain ⟨N,hN,_,hnd⟩ := normalizeFloor S
  have hν : ProjectiveOver (N.ν ≫ π) :=
    ⟨IsProjectiveMorphism.comp hN.1 hπ.1,by rw [Category.assoc,hπ.2,hN.2]⟩
  obtain ⟨d,hdim⟩ := dimensionNatural N.T
  have hlt : topologicalKrullDim N.T.S < topologicalKrullDim X.S := by
    rw [hnd,hdim]
    exact_mod_cast Nat.lt_succ_self d
  have hq : QCartier S.divisor := by
    apply hx
    intro P
    by_cases e : S = P
    · exact ⟨1,by simp [Prime.divisor,e]⟩
    · exact ⟨0,by simp [Prime.divisor,e]⟩
  obtain ⟨hu,hns⟩ := unitNormalization hp hd K (B-S.divisor)
    (by simpa using h) (by simp [Prime.divisor,hs]) hq N
  have hnX := h.1.2.1.1
  obtain ⟨m,hm,hmL⟩ := hc
  obtain ⟨A,hA⟩ := restrictCartier_exists hnX N.ν hmL
  obtain ⟨F,Θ,hmar⟩ := normalized_margin hp hd hπ hx h S hs N hN hn ha hm hA
  have hgen := ih _ hlt ⟨hd.1,hlt.trans hd.2⟩ hν F Θ A hmar
  have := N.finite
  exact semiOn_of_normalization hnX N hu hns m hm hA hgen (fun M hs _ =>
    finiteUniversalDescend hp N.n hu hs (N.i ≫ π) M)

/-- Specialization to the shared induction. The sole program used is the
one at the dimension of the normalized floor. -/
theorem generateFloorOfThrough [CharP k p] {n : ℕ} (hp : p.Prime)
    (hd : InRange p X) (hx : QFactorial X) (hX : topologicalKrullDim X.S = n)
    (ih : Through.{u} p (n-1))
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B L : Divisor X)
    (h : Dlt K B) (S : Prime X) (hs : B S = 1) (hc : QCartier L) (hn : Nef π L)
    (ha : Ample π (L-(K+B))) (ε : ℚ) (he : 0 < ε)
    (hf : Ample π (L-(ε:ℝ) • S.divisor)) :
    SemiampleQ π L := by
  refine generateFloorOfLower hp hd hx π hπ K B L h S hs hc hn ha ε he hf ?_
  intro Y v hlt _ hv F Θ A hm
  obtain ⟨d,hdim⟩ := dimensionNatural Y
  have hdim' : d < n := by
    rw [hdim,hX] at hlt
    exact_mod_cast hlt
  exact ((ih k d (by omega)).bpf v hv hdim F Θ A hm).1

end BCHM.Graphs
end
