module

public import BCHM.Session2.PencilDegrees
import BCHM.Session2.ResolutionFanBase
import BCHM.Session1.EffectiveDegree
import BCHM.Session3.GStepsNext
import BCHM.Session3.GStepsSupport
import BCHM.Session4.ExRationalLC
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the last step the wall is supported on the passed components.
Combine its pullback with the relatively ample total weight, and shrink
the combination rationally without losing any component of the weight.
Generation on the reduced union gives the other half of the nef test. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FinalFan
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {m : ℕ} {F : Fan m}

theorem transport (T U : FanModel F W) (i : Fin m)
    (g : Modification T.Y X) (h : Modification U.Y X)
    (hx : IsNormal X.S) (ht : IsNormal T.Y.S) (hu : IsNormal U.Y.S)
    (hs : Small h) {M : Divisor X} (hm : RCartier M)
    (hw : PullsTo g M (wall F T.E i))
    (he : ∀ j, g.f (T.E j).val = h.f (U.E j).val) :
    PullsTo h M (wall F U.E i) := by
  obtain ⟨G,hG,_,hp⟩ := pullbackExists hx hu h M hm
  suffices G = wall F U.E i by rwa [← this]
  ext P
  let Q : Prime X := ⟨_,hs P⟩
  obtain ⟨R,hR⟩ := (g.primeOver hx Q).exists
  rw [hp Q P rfl,← hw.pushesTo hx ht Q R hR]
  have hd (j) : (T.E j).divisor R = (U.E j).divisor P := by
    have hh : T.E j = R ↔ U.E j = P := by
      constructor
      · intro e
        exact (h.primeOver hx Q).unique ((he j).symm.trans (e ▸ hR)) rfl
      · intro e
        exact (g.primeOver hx Q).unique ((he j).trans (congrArg (fun Z => h.f Z.val) e)) hR
    simp [Prime.divisor,Finsupp.single_apply,hh]
  simp only [wall,left,right,Finsupp.finsetSum_apply,
    apply_ite (fun D : Divisor T.Y => D R),apply_ite (fun D : Divisor U.Y => D P),
    Finsupp.zero_apply,Finsupp.smul_apply,hd]

theorem wallRational (T : FanModel F W) (i : Fin m) : RationalDiv (wall F T.E i) := by
  intro P
  choose n hn using fun j => primeIntegral (T.E j) P
  refine ⟨∑ j : Fin (m+1), if j = 0 ∨ j = Fin.last m then 0
    else if j ≤ i.castSucc then ∑ l, if l < j then (det (F.v l) (F.v j) : ℚ) * n l else 0
    else ∑ l, if j < l then (det (F.v j) (F.v l) : ℚ) * n l else 0,?_⟩
  simp [wall,left,right,Finsupp.finsetSum_apply,apply_ite (fun D : Divisor T.Y => D P),zsmul_eq_mul,hn,
    apply_ite (fun x : ℚ => (x : ℝ))]

theorem totalRational (T : FanModel F W) : RationalDiv T.total := by
  intro P
  choose n hn using fun i => primeIntegral (T.E i) P
  exact ⟨∑ i, ((F.v i).1 : ℚ) * n i,by
    simp [FanModel.total,Finsupp.finsetSum_apply,nsmul_eq_mul,hn]⟩

theorem totalEffective (T : FanModel F W) : 0 ≤ T.total :=
  Finset.sum_nonneg fun _ _ => smul_nonneg (Nat.zero_le _) (primeEffective _)

theorem supported (T : FanModel F W) (i : Fin m) (hi : i.succ = Fin.last m)
    (P : Prime T.Y) (hp : T.total P = 0) : wall F T.E i P = 0 := by
  have hz (j : Fin (m+1)) (h : j < Fin.last m) : (T.E j).divisor P = 0 := by
    have hlt := FanBase.positive F j (Fin.last m) h
    have hr : 0 < (F.v j).1 := by simpa [det,F.last] using hlt
    have hnn (l : Fin (m+1)) (_ : l ∈ Finset.univ) : 0 ≤ ((F.v l).1 • (T.E l).divisor) P :=
      (smul_nonneg (Nat.zero_le _) (primeEffective (T.E l))) P
    rw [FanModel.total,Finsupp.finsetSum_apply] at hp
    have he := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hp j (Finset.mem_univ _)
    rw [Finsupp.smul_apply,nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_pos.mpr hr).ne'
  rw [wall,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = 0 ∨ j = Fin.last m
  · simp [hj]
  have hj' : j < Fin.last m := lt_of_le_of_ne (Fin.le_last _) (not_or.mp hj).2
  have hji : j ≤ i.castSucc := by
    rw [← hi] at hj'
    exact Nat.le_of_lt_succ hj'
  rw [if_neg hj,if_pos hji,left,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro l _
  split
  next hl => rw [Finsupp.smul_apply,hz l (hl.trans hj'),smul_zero]
  exact rfl

theorem nef [IsAlgClosed k] (T : FanModel F W) (hn : IsNormal T.Y.S)
    (hg : GeneratedOn T.total (support T.total)) : Nef T.f.f T.total := by
  have hr := realCartierOfFactorial T.fac T.total
  apply (nefCurveCriterion T.f.f T.f.projective hn T.total hr).mpr
  intro C _
  by_cases hz : C.f (genericPoint C.T.S) ∈ support T.total
  · exact degreeOnClosed hn C T.total _ hg fun x =>
      ((genericPoint_specializes x).map C.f.continuous).mem_closed (Graphs.support_closed _) hz
  exact effective_degree hn C hr (totalEffective T) hz

theorem perturb (T : FanModel F W) (A : Divisor T.Y)
    (ha : Ample T.f.f A) (hra : RationalDiv A)
    (hs : ∀ P : Prime T.Y, T.total P = 0 → A P = 0) :
    ∃ E : Divisor T.Y, QCartier E ∧ 0 ≤ E ∧ support E = support T.total ∧
      Ample T.f.f (T.total-E) := by
  choose b hb using fun P => exists_nat_gt (A P / T.total P)
  let n := T.total.support.sup b + 1
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let E := T.total - (n : ℝ)⁻¹ • A
  have hpos (P : Prime T.Y) (hp : P ∈ T.total.support) : 0 < E P := by
    have ht : 0 < T.total P :=
      lt_of_le_of_ne (totalEffective T P) (Finsupp.mem_support_iff.mp hp).symm
    have hl : b P ≤ n := (Finset.le_sup hp).trans (Nat.le_succ _)
    unfold E
    rw [Finsupp.sub_apply,
      Finsupp.smul_apply,smul_eq_mul,sub_pos,inv_mul_lt_iff₀ hn]
    exact (div_lt_iff₀ ht).mp ((hb P).trans_le (Nat.cast_le.mpr hl))
  have hz (P : Prime T.Y) (hp : P ∉ T.total.support) : E P = 0 := by
    have h := Finsupp.notMem_support_iff.mp hp
    simp [E,h,hs P h]
  refine ⟨E,Session4.rationalCartierOfReal (realCartierOfFactorial T.fac _) ?_,?_,?_,?_⟩
  · intro P
    obtain ⟨q,hq⟩ := totalRational T P
    obtain ⟨r,hr⟩ := hra P
    exact ⟨q - (n : ℚ)⁻¹ * r,by simp [E,hq,hr]⟩
  · intro P
    by_cases hp : P ∈ T.total.support
    · exact (hpos P hp).le
    · exact (hz P hp).ge
  · have hh : E.support = T.total.support := by
      ext P
      rw [Finsupp.mem_support_iff]
      exact ⟨fun h => Classical.byContradiction fun hp => h (hz P hp),fun hp => (hpos P hp).ne'⟩
    rw [support,support,hh]
  · unfold E
    rw [sub_sub_cancel]
    obtain ⟨r,c,D,hD,rfl⟩ := ha
    exact ⟨r,fun i => (n:ℝ)⁻¹*c i,D,fun i => ⟨mul_pos (inv_pos.mpr hn) (hD i).1,(hD i).2⟩,
      by simp only [Finset.smul_sum,mul_smul]⟩

theorem last [IsAlgClosed k] (S T : FanModel F W) (i : Fin m) (hi : i.succ = Fin.last m)
    (hs : IsNormal S.Y.S) (ht : IsNormal T.Y.S) (h : Advances S T i)
    (hg : GeneratedOn T.total (support T.total)) :
    Nef T.f.f T.total ∧ ∃ E : Divisor T.Y, QCartier E ∧ 0 ≤ E ∧
      support E = support T.total ∧ Ample T.f.f (T.total-E) := by
  obtain ⟨V,g,f,v,M,_,hc,_,hf,hg',_,_,hM,hw,_,ha,he,_⟩ := h
  have hp : ProjectiveOver (f.f ≫ v.f) := by rw [hc]; exact T.f.projective
  have hm := transport S T i g f hg'.2.1 hs ht hf (ampleReal hM) hw he
  have hr := realCartierOfFactorial T.fac (wall F T.E i)
  obtain ⟨u,hu,ha'⟩ := Graphs.composite_ample ht hg'.2.1 hp ha hM
    (Session4.restrictsOfPull f hg'.2.1 ht (ampleReal hM) hm) hr
  rw [hc] at ha'
  obtain ⟨ε,hε,hε'⟩ := ampleOpen _ T.f.projective ht _ _ ha' hr
  obtain ⟨r,hl,hh⟩ := exists_rat_btwn (lt_add_of_pos_right u hε)
  have hb := hε' (r-u) (by rw [abs_of_pos (sub_pos.mpr hl)]; linarith)
  rw [add_assoc,← add_smul,show u + ((r:ℝ)-u) = r by ring] at hb
  refine ⟨nef T ht hg,perturb T _ hb ?_ ?_⟩
  · intro P
    obtain ⟨q,hq⟩ := totalRational T P
    obtain ⟨a,ha⟩ := wallRational T i P
    exact ⟨q+r*a,by simp [hq,ha]⟩
  · intro P hp
    simp [hp,supported T i hi P hp]

end BCHM.Comparison.FinalFan
end
