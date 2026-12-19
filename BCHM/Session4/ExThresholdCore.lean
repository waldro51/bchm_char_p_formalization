module

public import BCHM.Numerical
public import BCHM.Session1.Linear
public import BCHM.Session4.ExPullback
import BCHM.Session4.ConeSlice
import BCHM.Session1.ProjectiveAmple
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import BCHM.Session4.ExRationalLC
import Mathlib.Analysis.Convex.Caratheodory

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {K B C : Divisor X} {v : ℝ}

/-- A finite common list for two lc boundaries with nonnegative weights.
A vertex is kept only when it has positive weight at some endpoint. -/
structure ScalingVertices (K B C : Divisor X) (v : ℝ) where
  count : ℕ
  Δ : Fin count → Divisor X
  lc : ∀ i, LC K (Δ i)
  qCartier : ∀ i, QCartier (K+Δ i)
  a : Fin count → ℝ
  b : Fin count → ℝ
  nonnegA : ∀ i, 0 ≤ a i
  nonnegB : ∀ i, 0 ≤ b i
  positive : ∀ i, 0 < a i + b i
  lower : K+B = ∑ i, a i • (K+Δ i)
  upper : K+B+v • C = ∑ i, b i • (K+Δ i)

theorem scalingVerticesOfHullWith (P : Divisor X → Prop)
    (h₀ : K+B ∈ convexHull ℝ
      {D : Divisor X | ∃ E : Divisor X, D = K+E ∧ LC K E ∧ QCartier D ∧ P E})
    (h₁ : K+B+v • C ∈ convexHull ℝ
      {D : Divisor X | ∃ E : Divisor X, D = K+E ∧ LC K E ∧ QCartier D ∧ P E}) :
    ∃ F : ScalingVertices K B C v, ∀ i, P (F.Δ i) := by
  obtain ⟨ι, _, A, a, hA, _, ha, _, hsumA⟩ := eq_pos_convex_span_of_mem_convexHull h₀
  obtain ⟨κ, _, J, b, hJ, _, hb, _, hsumJ⟩ := eq_pos_convex_span_of_mem_convexHull h₁
  choose D hD hDl hDq hDP using fun i => hA (Set.mem_range_self i)
  choose E hE hEl hEq hEP using fun j => hJ (Set.mem_range_self j)
  let F := ι ⊕ κ
  let e := (Fintype.equivFin F).symm
  let H : F → Divisor X := Sum.elim D E
  let a' : F → ℝ := Sum.elim a (fun _ => 0)
  let b' : F → ℝ := Sum.elim (fun _ => 0) b
  refine ⟨⟨_, H ∘ e, ?_, ?_, a' ∘ e, b' ∘ e, ?_, ?_, ?_, ?_, ?_⟩,?_⟩
  · intro i
    change LC K (H (e i))
    rcases e i with j | j
    · exact hDl j
    · exact hEl j
  · intro i
    change QCartier (K+H (e i))
    rcases e i with j | j
    · rw [show H (.inl j) = D j from rfl, ← hD]
      exact hDq j
    · rw [show H (.inr j) = E j from rfl, ← hE]
      exact hEq j
  · intro i
    change 0 ≤ a' (e i)
    rcases e i with j | j
    · exact (ha j).le
    · exact le_rfl
  · intro i
    change 0 ≤ b' (e i)
    rcases e i with j | j
    · exact le_rfl
    · exact (hb j).le
  · intro i
    change 0 < a' (e i) + b' (e i)
    rcases e i with j | j
    · simpa [a', b'] using ha j
    · simpa [a', b'] using hb j
  · rw [show (∑ i, (a' ∘ e) i • (K+(H ∘ e) i)) = ∑ j, a' j • (K+H j) from
      Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]
    simpa [H, a', ← hD] using hsumA.symm
  · rw [show (∑ i, (b' ∘ e) i • (K+(H ∘ e) i)) = ∑ j, b' j • (K+H j) from
      Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]
    simpa [H, b', ← hE] using hsumJ.symm

  · intro i
    change P (H (e i))
    rcases e i with j | j
    · exact hDP j
    · exact hEP j

theorem scalingVerticesOfHull
    (h₀ : K+B ∈ convexHull ℝ
      {D : Divisor X | ∃ E : Divisor X, D = K+E ∧ LC K E ∧ QCartier D})
    (h₁ : K+B+v • C ∈ convexHull ℝ
      {D : Divisor X | ∃ E : Divisor X, D = K+E ∧ LC K E ∧ QCartier D}) :
    Nonempty (ScalingVertices K B C v) := by
  have hs : {D : Divisor X | ∃ E : Divisor X, D = K+E ∧ LC K E ∧ QCartier D} ⊆
      {D : Divisor X | ∃ E : Divisor X, D = K+E ∧ LC K E ∧ QCartier D ∧ True} :=
    fun _ ⟨E,he,hl,hq⟩ => ⟨E,he,hl,hq,trivial⟩
  obtain ⟨F,_⟩ := scalingVerticesOfHullWith (fun _ => True)
    (convexHull_mono hs h₀) (convexHull_mono hs h₁)
  exact ⟨F⟩

variable [IsAlgClosed k] {p n : ℕ} [CharP k p]

theorem scalingDegreeOnRay (α : CurveClass X) (Z : Curve X)
    {s : ℝ} (hEq : Z.cls = s • α) (D : Divisor X) (hD : RCartier D) :
    degree Z D = s * α D := by
  simpa [Curve.cls, hD] using congrArg (fun β : CurveClass X => β D) hEq

omit [CharP k p] in
/-- Choosing a least ray multiplier yields simultaneous degree bounds
from a finite list of individual bounds. -/
theorem shortOnRayFromBounds (h : LC K B) (F : ScalingVertices K B C v)
    (α : CurveClass X) (hneg : α (K+B) < 0)
    (hStart : ∃ (Z : Curve X) (s : ℝ), Z.Vertical π ∧ 0 < s ∧ Z.cls = s • α ∧
      -(2 * (n : ℝ)) ≤ degree Z (K+B))
    (hVertex : ∀ i, α (K+F.Δ i) < 0 →
      ∃ (Z : Curve X) (s : ℝ), Z.Vertical π ∧ 0 < s ∧ Z.cls = s • α ∧
        -(2 * (n : ℝ)) ≤ degree Z (K+F.Δ i)) :
    ∃ (Z : Curve X) (s : ℝ), Z.Vertical π ∧ 0 < s ∧ Z.cls = s • α ∧
      -(2 * (n : ℝ)) ≤ degree Z (K+B) ∧ ∀ i, -(2 * (n : ℝ)) ≤ degree Z (K+F.Δ i) := by
  obtain ⟨Z₀,s₀,hZ₀,hs₀,hEq₀,hlen₀⟩ := hStart
  have hex (i : Fin F.count) : ∃ (Z : Curve X) (s : ℝ), Z.Vertical π ∧ 0 < s ∧
      Z.cls = s • α ∧ (α (K+F.Δ i) < 0 → -(2 * (n : ℝ)) ≤ degree Z (K+F.Δ i)) := by
    by_cases hi : α (K+F.Δ i) < 0
    · obtain ⟨Z,s,hZ,hs,hEq,hLen⟩ := hVertex i hi
      exact ⟨Z,s,hZ,hs,hEq,fun _ => hLen⟩
    · exact ⟨Z₀,s₀,hZ₀,hs₀,hEq₀,fun hlt => (hi hlt).elim⟩
  choose Z s hZ hs hEq hbd using hex
  let L : Finset ℝ := insert s₀ (Finset.univ.image s)
  have hL : L.Nonempty := Finset.insert_nonempty _ _
  let t := L.min' hL
  have ht₀ : t ≤ s₀ := Finset.min'_le L _ (Finset.mem_insert_self _ _)
  have hti (i : Fin F.count) : t ≤ s i :=
    Finset.min'_le L _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hmin : ∃ Z : Curve X, Z.Vertical π ∧ 0 < t ∧ Z.cls = t • α := by
    rcases Finset.mem_insert.mp (Finset.min'_mem L hL) with ht | ht
    · change t = s₀ at ht
      simpa only [ht] using (show ∃ Z : Curve X, Z.Vertical π ∧ 0 < s₀ ∧ Z.cls = s₀ • α from
        ⟨Z₀, hZ₀, hs₀, hEq₀⟩)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
      change s i = t at hi
      exact ⟨Z i, hZ i, hi ▸ hs i, hi ▸ hEq i⟩
  obtain ⟨Z₁, hZ₁, ht, hEq₁⟩ := hmin
  refine ⟨Z₁, t, hZ₁, ht, hEq₁, ?_, ?_⟩
  · have hrc := h.2.1.2.2
    rw [scalingDegreeOnRay α Z₁ hEq₁ _ hrc]
    rw [scalingDegreeOnRay α Z₀ hEq₀ _ hrc] at hlen₀
    exact hlen₀.trans (mul_le_mul_of_nonpos_right ht₀ hneg.le)
  · intro i
    have hrc := (F.lc i).2.1.2.2
    rw [scalingDegreeOnRay α Z₁ hEq₁ _ hrc]
    by_cases hn : α (K+F.Δ i) < 0
    · have hbd' := hbd i hn
      rw [scalingDegreeOnRay α (Z i) (hEq i) _ hrc] at hbd'
      exact hbd'.trans (mul_le_mul_of_nonpos_right (hti i) hn.le)
    · have hnonneg := mul_nonneg ht.le (le_of_not_gt hn)
      have hM : 0 ≤ 2 * (n : ℝ) := by positivity
      linarith


omit [CharP k p] in
/-- Simultaneous degree bounds on a finite rational frame imply that the
scaling ratios above a positive cutoff form a finite set. -/
theorem finiteHighRatiosFromBounds (h : LC K B) (F : ScalingVertices K B C v)
    (hv : 0 < v) (hC : RCartier C) (n : ℕ)
    (hSample : ∀ α : CurveClass X, Extremal π α → α (K+B) < 0 →
      ∃ (Z : Curve X) (s : ℝ), Z.Vertical π ∧ 0 < s ∧ Z.cls = s • α ∧
        -(2 * (n : ℝ)) ≤ degree Z (K+B) ∧ ∀ i, -(2 * (n : ℝ)) ≤ degree Z (K+F.Δ i))
    (ℓ : ℝ) (hℓ : 0 < ℓ) :
    {t : ℝ | ℓ ≤ t ∧ ∃ α, Extremal π α ∧ α (K+B) < 0 ∧ 0 < α C ∧
      t = -α (K+B) / α C}.Finite := by
  have hx := h.2.1.1
  have hrc := h.2.1.2.2
  let D := K+B
  let M : ℝ := 2*n
  let w (i : Fin F.count) := F.a i + F.b i
  let hcap (i : Fin F.count) := (M*(v/ℓ) + M * ∑ j, w j) / w i
  have hj (i : Fin F.count) := (F.lc i).2.1.2.2
  choose m hm hm' using F.qCartier
  let S (i : Fin F.count) : Set ℤ :=
    Set.Icc ⌊-(m i : ℝ)*M⌋ ⌈(m i : ℝ)*hcap i⌉
  let get (z : Fin F.count → ℤ) (i : Fin F.count) : ℝ := (z i : ℝ)/(m i : ℝ)
  let da (z : Fin F.count → ℤ) := ∑ i, F.a i * get z i
  let db (z : Fin F.count → ℤ) := ∑ i, F.b i * get z i
  let rat (z : Fin F.count → ℤ) := v * da z / (da z - db z)
  apply ((Set.Finite.pi' fun i => Set.finite_Icc (⌊-(m i : ℝ)*M⌋ : ℤ)
    ⌈(m i : ℝ)*hcap i⌉).image rat).subset
  rintro t ⟨ht, α, he, hneg, hc, rfl⟩
  obtain ⟨Z, s, hvZ, hs, hZ, hDlow, hlow⟩ := hSample α he hneg
  have hde : degree Z D < 0 := by
    rw [scalingDegreeOnRay α Z hZ _ hrc]
    exact mul_neg_of_pos_of_neg hs hneg
  have hdC : 0 < degree Z C := by
    rw [scalingDegreeOnRay α Z hZ _ hC]
    exact mul_pos hs hc
  have hcompare : ℓ ≤ -degree Z D / degree Z C := by
    rw [scalingDegreeOnRay α Z hZ _ hrc, scalingDegreeOnRay α Z hZ _ hC, ← mul_neg, mul_div_mul_left _ _ hs.ne']
    exact ht
  have hCcap : degree Z C ≤ M/ℓ := by
    have hM : -(M : ℝ) ≤ degree Z D := hDlow
    have hmul := (le_div_iff₀ hdC).mp hcompare
    apply (le_div_iff₀ hℓ).mpr
    linarith
  have hU : degree Z (D+v • C) ≤ M*(v/ℓ) := by
    rw [linearDegree hx Z _ _ _ hrc hC]
    have hbound := mul_le_mul_of_nonneg_left hCcap hv.le
    calc
      _ ≤ 0 + v*(M/ℓ) := add_le_add hde.le hbound
      _ = _ := by ring
  have hda : degree Z D = ∑ i, F.a i * degree Z (K+F.Δ i) := by
    rw [show D = ∑ i, F.a i • (K+F.Δ i) from F.lower,
      Session1.degree_sum hx Z _ _ (fun i => Session1.realSmul (hj i) _)]
    simp only [Session1.degree_smul hx Z (hj _)]
  have hdb : degree Z (D+v • C) = ∑ i, F.b i * degree Z (K+F.Δ i) := by
    rw [show D+v • C = ∑ i, F.b i • (K+F.Δ i) from F.upper,
      Session1.degree_sum hx Z _ _ (fun i => Session1.realSmul (hj i) _)]
    simp only [Session1.degree_smul hx Z (hj _)]
  have hcap' (i : Fin F.count) : degree Z (K+F.Δ i) ≤ hcap i := by
    have hsumNonneg (j : Fin F.count) : 0 ≤ w j * (degree Z (K+F.Δ j)+M) :=
      mul_nonneg (F.positive j).le (by linarith [hlow j])
    have hsum : ∑ j, w j * (degree Z (K+F.Δ j)+M) =
        degree Z D + degree Z (D+v • C) + M*∑ j, w j := by
      simp only [mul_add, Finset.sum_add_distrib, mul_comm _ M, hda, hdb]
      congr 1
      · simp [w, add_mul, Finset.sum_add_distrib]
      · rw [Finset.mul_sum]
    have hi := Finset.single_le_sum (f := fun j => w j*(degree Z (K+F.Δ j)+M))
      (fun j _ => hsumNonneg j) (Finset.mem_univ i)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hWi := mul_nonneg (F.positive i).le hM
    have hlim : w i * degree Z (K+F.Δ i) ≤ M*(v/ℓ) + M*∑ j, w j := by
      rw [hsum, mul_add] at hi
      linarith
    exact (le_div_iff₀ (F.positive i)).mpr (by simpa [mul_comm] using hlim)
  obtain ⟨z, hz⟩ : ∃ z : Fin F.count → ℤ,
      ∀ i, (m i : ℝ) * degree Z (K+F.Δ i) = z i := by
    have hget (i : Fin F.count) : ∃ z : ℤ, (m i : ℝ) * degree Z (K+F.Δ i) = z := by
      obtain ⟨z, hz⟩ := integralDegree hx Z _ (hm' i)
      rw [← Nat.cast_smul_eq_nsmul ℝ, Session1.degree_smul hx Z (hj i)] at hz
      exact ⟨z, hz⟩
    choose z hz using hget
    exact ⟨z, hz⟩
  have hz' : z ∈ Set.pi Set.univ S := by
    intro i _
    have hmi : 0 ≤ (m i : ℝ) := Nat.cast_nonneg _
    have hlo := mul_le_mul_of_nonneg_left (hlow i) hmi
    have hhi := mul_le_mul_of_nonneg_left (hcap' i) hmi
    rw [hz] at hlo hhi
    exact ⟨by exact_mod_cast (Int.floor_le _).trans (by linarith : -(m i : ℝ)*M ≤ z i),
      by exact_mod_cast hhi.trans (Int.le_ceil _)⟩
  have hget (i : Fin F.count) : get z i = degree Z (K+F.Δ i) := by
    change (z i : ℝ) / (m i : ℝ) = _
    rw [← hz, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hm i).ne')]
  have hEqA : da z = degree Z D := by simp only [da, hget, hda]
  have hEqB : db z = degree Z (D+v • C) := by simp only [db, hget, hdb]
  refine ⟨z, fun i => hz' i trivial, ?_⟩
  change v * da z / (da z - db z) = _
  rw [hEqA, hEqB, linearDegree hx Z _ _ _ hrc hC]
  have hEq : degree Z D - (degree Z D + v*degree Z C) = -(v*degree Z C) := by ring
  rw [hEq, scalingDegreeOnRay α Z hZ _ hrc, scalingDegreeOnRay α Z hZ _ hC]
  field_simp


omit [CharP k p] in
/-- A non-nef real Cartier divisor is negative on an extremal ray.
Minimize its degree on an ample slice and take an extreme point
of the resulting face. -/
theorem extremalOfNonNef (hπ : ProjectiveOver π) (hx : IsNormal X.S) (D : Divisor X)
    (hD : RCartier D) (hn : ¬ Nef π D) : ∃ α : CurveClass X, Extremal π α ∧ α D < 0 := by
  obtain ⟨H,hH,_⟩ := Session1.effectiveAmple hx hπ
  obtain ⟨hCompact,hPositive⟩ := compactBase hx π hπ H hH
  have hCurve : ∃ Z : Curve X, Z.Vertical π ∧ degree Z D < 0 := by
    by_contra! hnone
    exact hn ((nefCurveCriterion π hπ hx D hD).mpr hnone)
  obtain ⟨Z,hZ,hNeg⟩ := hCurve
  have hZneg : Z.cls D < 0 := by simpa only [Curve.cls,ite_eq_left hD] using hNeg
  have hZne : Z.cls ≠ 0 := by
    intro he
    rw [he] at hZneg
    exact (lt_irrefl (0 : ℝ)) hZneg
  have hp := hPositive Z.cls (Session1.curve_mem hZ) hZne
  let γ := (Z.cls H)⁻¹ • Z.cls
  have hγ : γ ∈ slice π H := ⟨Session1.cone_scale (Session1.curve_mem hZ) (inv_pos.mpr hp).le,
    inv_mul_cancel₀ hp.ne'⟩
  have hγneg : γ D < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hp) hZneg
  obtain ⟨β,hβ,hmin⟩ := hCompact.exists_isMinOn ⟨γ,hγ⟩ (continuous_apply D).continuousOn
  let T := {α ∈ slice π H | α D = β D}
  have hT : IsCompact T := hCompact.inter_right (isClosed_eq (continuous_apply D) continuous_const)
  obtain ⟨α,hα⟩ := hT.extremePoints_nonempty ⟨β,hβ,rfl⟩
  have hαex : α ∈ (slice π H).extremePoints ℝ := by
    refine mem_extremePoints.mpr ⟨hα.1.1,?_⟩
    intro γ hγ δ hδ hα'
    obtain ⟨a,b,ha,hb,hab,he⟩ := hα'
    have he' : a * γ D+b * δ D = β D :=
      (congrFun he D).trans hα.1.2
    have hγ' : β D ≤ γ D := hmin hγ
    have hδ' : β D ≤ δ D := hmin hδ
    have hTotal : a * (γ D-β D)+b * (δ D-β D) = 0 := by
      calc
        _ = (a * γ D+b * δ D)-(a+b)*β D := by ring
        _ = 0 := by rw [he',hab,one_mul,sub_self]
    have hA := mul_nonneg ha.le (sub_nonneg.mpr hγ')
    have hB := mul_nonneg hb.le (sub_nonneg.mpr hδ')
    have hdA : γ D = β D := by
      have heA : a * (γ D-β D) = 0 := by linarith only [hA,hB,hTotal]
      exact sub_eq_zero.mp ((mul_eq_zero.mp heA).resolve_left ha.ne')
    have hdB : δ D = β D := by
      have heB : b * (δ D-β D) = 0 := by linarith only [hA,hB,hTotal]
      exact sub_eq_zero.mp ((mul_eq_zero.mp heB).resolve_left hb.ne')
    exact (mem_extremePoints.mp hα).2 _ ⟨hγ,hdA⟩ _ ⟨hδ,hdB⟩ ⟨a,b,ha,hb,hab,he⟩
  exact ⟨α,extremeSlice hπ hx hH hαex,hα.1.2.symm ▸ (hmin hγ).trans_lt hγneg⟩

omit [CharP k p] in
/-- Finite scaling ratios above a positive cutoff imply that the nef
threshold is reached on a negative extremal ray. -/
theorem attainingRayFromFiniteRatios (hπ : ProjectiveOver π) (h : LC K B)
    (hv : 0 < v) (hC : RCartier C) (hupper : Nef π (K+B+v • C))
    (u : ℝ) (hu : 0 < u) (huv : u ≤ v)
    (hmin : IsLeast {t : ℝ | 0 ≤ t ∧ Nef π (K+B+t • C)} u)
    (hRatios : ∀ ℓ : ℝ, 0 < ℓ →
      {t : ℝ | ℓ ≤ t ∧ ∃ α, Extremal π α ∧ α (K+B) < 0 ∧ 0 < α C ∧
        t = -α (K+B) / α C}.Finite) :
    ∃ α : CurveClass X, Extremal π α ∧ α (K+B) < 0 ∧ α (K+B+u • C) = 0 := by
  let D := K+B
  have hx := h.2.1.1
  have hD := h.2.1.2.2
  have hrc (t : ℝ) : RCartier (D+t • C) := Session1.realAdd hD (Session1.realSmul hC t)
  have huN := hmin.1.2
  have hline {α : CurveClass X} (hα : α ∈ Cone π) (t : ℝ) :
      α (D+t • C) = α D + t*α C := Session1.cone_linear hx hD hC t hα
  have hnonneg {α : CurveClass X} (hα : α ∈ Cone π) (t : ℝ) (hn : Nef π (D+t • C)) :
      0 ≤ α (D+t • C) := by
    exact Session1.cone_nonneg (hrc t) ((nefCurveCriterion π hπ hx _ (hrc t)).mp hn) hα
  let S := {r : ℝ | u/2 ≤ r ∧ ∃ α, Extremal π α ∧ α D < 0 ∧ 0 < α C ∧ r = -α D / α C}
  have hS : S.Finite := hRatios (u/2) (by positivity)
  have hbetter (t : ℝ) (ht₀ : u/2 ≤ t) (ht : t < u) : ∃ r ∈ S, t < r := by
    have ht' : 0 ≤ t := (by positivity : 0 ≤ u/2).trans ht₀
    have hnot : ¬ Nef π (D+t • C) := fun hn => (not_le_of_gt ht) (hmin.2 ⟨ht', hn⟩)
    obtain ⟨α,hα,hαt⟩ := extremalOfNonNef hπ hx (D+t • C) (hrc t) hnot
    have hαD : α D < 0 := by
      by_contra! hD₀
      have hαv := hnonneg hα.1 v hupper
      rw [hline hα.1 t] at hαt
      rw [hline hα.1 v] at hαv
      by_cases hαC : 0 ≤ α C
      · exact (not_lt_of_ge (add_nonneg hD₀ (mul_nonneg ht' hαC))) hαt
      · have htV := mul_le_mul_of_nonpos_right (ht.le.trans huv) (le_of_not_ge hαC)
        linarith only [hαt,hαv,htV]
    have hvα := hnonneg hα.1 v hupper
    rw [hline hα.1 v] at hvα
    have hαC : 0 < α C := by
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos hv.le hn]
    have hlt : t < -α D / α C := by
      rw [hline hα.1 t] at hαt
      exact (lt_div_iff₀ hαC).mpr (by linarith)
    exact ⟨_, ⟨ht₀.trans hlt.le, α, hα, hαD, hαC, rfl⟩, hlt⟩
  obtain ⟨r₀, h₀, _⟩ := hbetter (u/2) le_rfl (by linarith)
  have hS' : hS.toFinset.Nonempty := ⟨r₀, hS.mem_toFinset.mpr h₀⟩
  let r := hS.toFinset.max' hS'
  have hrmem : r ∈ S := hS.mem_toFinset.mp (Finset.max'_mem _ _)
  obtain ⟨hr₀, α, hα, hαD, hαC, hr⟩ := hrmem
  have hrle : r ≤ u := by
    rw [hr, div_le_iff₀ hαC]
    have huα := hnonneg hα.1 u huN
    rw [hline hα.1 u] at huα
    linarith
  have hre : r = u := by
    by_contra hne
    have hlt := lt_of_le_of_ne hrle hne
    obtain ⟨t, ht, htt⟩ := hbetter ((r+u)/2) (by linarith) (by linarith)
    have hmax : t ≤ r := Finset.le_max' _ _ (hS.mem_toFinset.mpr ht)
    linarith
  refine ⟨α, hα, hαD, ?_⟩
  rw [hline hα.1 u, ← hre, hr, div_mul_cancel₀ _ hαC.ne']
  exact add_neg_cancel _

omit [CharP k p] in
/-- Closedness gives a least nef parameter. Finite scaling ratios above
each positive cutoff provide an extremal ray at the threshold. -/
theorem scalingThresholdOfFiniteRatios (hπ : ProjectiveOver π) (h : LC K B)
    (hv : 0 < v) (hc : RCartier C) (hn : Nef π (K+B+v • C)) (hneg : ¬ Nef π (K+B))
    (hRatios : ∀ ℓ : ℝ, 0 < ℓ →
      {t : ℝ | ℓ ≤ t ∧ ∃ α, Extremal π α ∧ α (K+B) < 0 ∧ 0 < α C ∧
        t = -α (K+B) / α C}.Finite) :
    ∃ (u : ℝ) (α : CurveClass X), 0 < u ∧ u ≤ v ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ Nef π (K+B+t • C)} u ∧
      Extremal π α ∧ α (K+B) < 0 ∧ α (K+B+u • C) = 0 := by
  have hx := h.2.1.1
  have hd := h.2.1.2.2
  have ht (t : ℝ) := Session1.realAdd hd (Session1.realSmul hc t)
  let S := {t : ℝ | 0 ≤ t ∧ Nef π (K+B+t • C)}
  have hS : IsClosed S := by
    have heq : S = Set.Ici 0 ∩ ⋂ (Z : Curve X) (_ : Z.Vertical π),
        {t : ℝ | 0 ≤ degree Z (K+B) + t*degree Z C} := by
      ext t
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter]
      rw [nefCurveCriterion π hπ hx _ (ht t)]
      simp only [linearDegree hx _ _ _ _ hd hc]
    rw [heq]
    refine isClosed_Ici.inter (isClosed_iInter fun Z => isClosed_iInter fun _ => ?_)
    exact isClosed_le continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  let u := sInf S
  have hleast : IsLeast S u := hS.isLeast_csInf ⟨v, hv.le, hn⟩ ⟨0, fun t ht => ht.1⟩
  have huPos : 0 < u := by
    refine lt_of_le_of_ne hleast.1.1 ?_
    intro heq
    apply hneg
    simpa [← heq] using hleast.1.2
  have hle : u ≤ v := hleast.2 (show v ∈ S from ⟨hv.le, hn⟩)
  suffices ∃ α : CurveClass X, Extremal π α ∧ α (K+B) < 0 ∧ α (K+B+u • C) = 0 by
    obtain ⟨α, he, hαneg, hwall⟩ := this
    exact ⟨u, α, huPos, hle, hleast, he, hαneg, hwall⟩
  exact attainingRayFromFiniteRatios hπ h hv hc hn u huPos hle hleast hRatios

end BCHM.Session4
end
end
