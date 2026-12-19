module

public import BCHM.Session1.SystemsIncidenceDescent
import BCHM.Session1.SystemsMeeting
import BCHM.Session1.SystemsResolution
import BCHM.Session1.SystemsTwists
import BCHM.Session4.FibreDimensions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From systems on the lower-dimensional pair to ordinary computing
rows in the prescribed dimension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z : Variety k}
    {K B : Divisor X} {m n l N p : ℕ} {π : X.S ⟶ Z.S}
    {M : Fin n → Mark X} {δ : ℚ} {v : Fin n → ℚ}
    {w : Fin m → Fin n → ℚ}

theorem fractional_pull
    (hk : IsCanonical K) (hj : IsCanonical (pullLinear K))
    (hf : Fractions B (K+B) (fun i => (M i).G))
    {D : Fin n → Divisor (line X)}
    (he : ∀ i, LinEq (D i) (N • pullLinear (M i).G)) :
    Fractions (pullLinear B) (pullLinear K+pullLinear B) D := by
  apply fractions (N := N) hk hj hf
  intro Q
  choose s hs using he
  have hz (i) : D i Q = N * pull (M i).G Q + (ord Q (s i) : ℝ) := by
    have hh := (hs i).2 Q
    rw [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul] at hh
    exact (sub_eq_iff_eq_add'.mp hh)
  rcases primeOrGeneric Q with hc|hc
  · let P : Prime X := ⟨_,hc⟩
    have hp : proj X Q.val = P.val := rfl
    exact Or.inl ⟨P,pull_prime _ hp,fun i => ⟨_,(hz i).trans (by rw [pull_prime _ hp])⟩⟩
  exact Or.inr ⟨pull_generic _ hc,fun i => ⟨_,(hz i).trans
    (by rw [pull_generic _ hc,mul_zero,zero_add])⟩⟩

private theorem class_pull [IsNormal (line X).S] (hx : IsNormal X.S)
    (hπ : Contraction (lineMap π)) {D : Fin n → Divisor (line X)}
    (he : ∀ i, LinEq (D i) (N • pullLinear (M i).G))
    (hr : ∀ i, QRel π (M i).G (((v i / δ : ℚ) : ℝ) • (-(K+B)))) :
    ∀ i, QRel (lineMap π) (D i)
      (((N * v i / δ : ℚ) : ℝ) • (-(pullLinear K+pullLinear B))) := by
  intro i
  have h := relOfLin inferInstance hπ (he i) (qRel_proj hx hπ (hr i))
  rw [map_smul,map_neg,map_add,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    ← Rat.cast_natCast,← Rat.cast_mul,← mul_div_assoc] at h
  exact h


set_option maxHeartbeats 1800000 in
theorem newRows [CharP k p] (hp : p.Prime) (hchar : l < p)
    (hm : 0 < m) (hn : l*(l+1)*(2*l+1) < N) (hδ : 0 < δ)
    (hw : ∀ j i, 0 ≤ w j i ∧ w j i ≤ 2*(l : ℚ)+1)
    (he : ∀ j, ∑ i, w j i * v i = δ)
    (hd : topologicalKrullDim X.S + 1 = l)
    (hz : topologicalKrullDim Z.S < topologicalKrullDim X.S)
    (hπ : Contraction π) (h : LC K B)
    (hb : RationalDiv B) (hq : QCartier (K+B)) (ha : Ample π (-(K+B)))
    (hf : Fractions B (K+B) (fun i => (M i).G))
    (hr : ∀ i, QRel π (M i).G (((v i / δ : ℚ) : ℝ) • (-(K+B))))
    (ht : ∀ j, TestSystems K B M (fun i => (w j i : ℝ)) false) :
    ∃ (Y Z : Variety k) (π : Y.S ⟶ Z.S) (J Θ : Divisor Y) (D : Fin n → Divisor Y),
      topologicalKrullDim Y.S = l ∧ topologicalKrullDim Z.S < topologicalKrullDim Y.S ∧
      Contraction π ∧ LC J Θ ∧ RationalDiv Θ ∧ QCartier (J+Θ) ∧ Ample π (-(J+Θ)) ∧
      Fractions Θ (J+Θ) D ∧
      (∀ i, 0 ≤ D i ∧ QCartier (D i) ∧
        QRel π (D i) ((((N : ℚ)*v i / δ : ℚ) : ℝ) • (-(J+Θ)))) ∧
      ∀ j, Completion π J (Θ + ∑ i, ((w j i : ℝ)/N) • D i) := by
  have hx := h.2.1.1
  obtain ⟨d,hd'⟩ := Session4.dimensionNatural X
  obtain ⟨z,hz'⟩ := Session4.dimensionNatural Z
  have hl : d+1 = l := by rw [hd'] at hd; exact_mod_cast hd
  have hpos : 0 < l := by omega
  have hn' := Nat.zero_lt_of_lt hn
  obtain ⟨R⟩ := resolveSubpairSystems hp h.2.1 M
  obtain ⟨T,hT,hbound⟩ := R.reducedSubpair h.2.1
  have hy := R.base.1
  have hreg : Graphs.Regular R.Y := fun y => (hT.2 y).1
  have := lineNormal hx
  have := lineNormal hy
  have hπ' := lineContraction hπ hx
  have hr' := reduced_proj hy R.smooth hT
  obtain ⟨b,hb'⟩ := lineModification R.a
  obtain ⟨D,A,hA,hlin,hD,hpull⟩ := makeColumns (N := N) hp hx hreg
    ((Meeting.modificationDim R.a).trans hd') hl.le hchar hb' hT.2 R.rep
  have hc := canonical_proj hx h.2.1.2.1
  have hJ := canonical_proj hy R.base.2.1
  have hpush := pushes_proj hy hb' R.pushes
  have hcrep := pulls_proj hx hy hb' R.crepant
  rw [map_add,map_add] at hcrep
  have hq' := qCartier_proj hx hq
  rw [map_add] at hq'
  have ha' := ample_proj hx ha
  rw [map_neg,map_add] at ha'
  have hclass := class_pull hx hπ' hlin hr
  have hw' (j : Fin m) (i : Fin n) :
      0 ≤ (w j i : ℝ) ∧ (w j i : ℝ) ≤ 2*(l : ℝ)+1 := by exact_mod_cast hw j i
  have hm' (j : Fin m) : pullLinear R.G + ∑ i, (w j i : ℝ) • pullLinear (R.F i) ≤
      pullLinear T := by
    simpa only [map_add,map_sum,map_smul] using le_proj (hbound _ (ht j))
  have hle : pullLinear R.G ≤ pullLinear T := by
    let j : Fin m := ⟨0,hm⟩
    refine le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      smul_nonneg (hw' j i).1 ?_)) (hm' j)
    have hn' : 0 ≤ R.F i := fun P => MarkOrder.nonneg hx hy ((R.rep i).value hy P)
    simpa only [map_zero] using le_proj hn'
  have hlc : LC (pullLinear K) (pullLinear B) := by
    have hb' := GoodList.subLC hA hp hpos hn (lineRegular R.smooth) hJ hr' hle
      (fun _ => 0) (fun _ => ⟨le_rfl,by positivity⟩)
    have hb'' : SubLC (pullLinear R.L) (pullLinear R.G) := by simp at hb'; exact hb'
    exact ⟨by simpa only [map_zero] using le_proj h.1,
      descend b ⟨inferInstance,hc,qCartierReal hq'⟩ hb'' hpush hcrep⟩
  refine ⟨line X,line Z,lineMap π,pullLinear K,pullLinear B,D,(lineDim X).trans hd,?_,
    hπ',hlc,rational_proj hb,hq',ha',fractional_pull h.2.1.2.1 hc hf hlin,
    fun i => ⟨(hD i).1,(hD i).2,hclass i⟩,fun j => ?_⟩
  · rw [lineDim,lineDim,hd',hz']
    rw [hd',hz'] at hz
    have hzd : z < d := by exact_mod_cast hz
    exact_mod_cast Nat.succ_lt_succ hzd
  · exact completion hn' hδ (he j) hclass (GoodList.row hA hp hpos hn
      (lineRegular R.smooth) hJ hr' b hlc hpush hcrep hpull hD _ (hw' j) (hm' j))

end BCHM.Bounded.Incidence
end
