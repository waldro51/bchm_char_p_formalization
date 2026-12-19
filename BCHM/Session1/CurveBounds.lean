module

public import BCHM.Session1.ChartClearing
public import BCHM.Session1.BBDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform domination on vertical curves by an ample Cartier degree. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem degree_value (hn : IsNormal X.S) (C : Curve X)
    {D : Divisor X} {G : Divisor C.T} (hg : Restricts C.f D G) :
    degree C D = total C.T G := by
  unfold degree
  have hs : {d | ∃ H : Divisor C.T, Restricts C.f D H ∧ d = H.sum (fun _ x => x)} =
      {total C.T G} := by
    ext d
    constructor
    · rintro ⟨H,hH,rfl⟩
      exact total_unique hn C hH hg
    · rintro (rfl : d = total C.T G)
      exact ⟨G, hg, rfl⟩
  rw [hs, csInf_singleton]

theorem degree_cartier (hx : IsNormal X.S) (C : Curve X)
    {D : Divisor X} {G : Divisor C.T} (hg : RestrictsCartier C.f D G) :
    degree C D = total C.T G :=
  degree_value hx C ⟨1, fun _ => 1, fun _ => D, fun _ => G, fun _ => hg,
    by simp, by simp⟩

theorem ample_degree (hx : IsNormal X.S) {H : Divisor X} (hh : AmpleCartier π H)
    {C : Curve X} (hv : C.Vertical π) : 0 < degree C H := by
  obtain ⟨G,hg⟩ := restrictCartier_exists hx C.f hh.1
  rw [degree_cartier hx C hg]
  exact ampleCurveTotal hx hh hv hg

theorem degree_of_section (hx : IsNormal X.S) (C : Curve X) {D : Divisor X}
    {G : Divisor C.T} (hg : RestrictsCartier C.f D G)
    {W : X.S.Opens} (hc : ∀ x, C.f x ∈ W) {s : X.F}
    (hs : IsSection D W 1 s) (hp : GeneratesAt D 1 s (C.f (genericPoint C.T.S))) :
    0 ≤ total C.T G := by
  obtain ⟨w, L, hl, hh⟩ := pulledSection hx hg hc hp.1 hs hp
  have h : 0 ≤ total C.T (L + G) := Finset.sum_nonneg fun i _ => (hh i).1
  rwa [map_add, degree_principal C hl, zero_add] at h

theorem bound_below (hx : IsNormal X.S) {H D : Divisor X} (hh : AmpleCartier π H)
    (hd : Cartier D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ C : Curve X, C.Vertical π → 0 ≤ degree C D + M * degree C H := by
  have h (x : X.S) : ∃ V : U.S.affineOpens, π x ∈ V.val := by
    obtain ⟨V,ha,hv,_⟩ := exists_isAffineOpen_mem_and_subset
      (show π x ∈ (⊤ : U.S.Opens) from trivial)
    exact ⟨⟨V,ha⟩,hv⟩
  choose V hv using h
  choose n w B hb hbV hs hg using fun x => local_section hx hd hh (V x) x (hv x)
  have := X.compact
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (B x : Set X.S)) (fun x => (B x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hb x⟩)
  refine ⟨(S.sup n : ℕ), Nat.cast_nonneg _, fun C hc => ?_⟩
  obtain ⟨x,hxS,he⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ (C.f (genericPoint C.T.S))))
  have hc' (y : C.T.S) : C.f y ∈ π ⁻¹ᵁ (V x).val := by
    change π (C.f y) ∈ (V x).val
    rw [hc y (genericPoint C.T.S)]
    exact hbV x he
  obtain ⟨A,ha⟩ := restrictCartier_exists hx C.f hd
  obtain ⟨E,he'⟩ := restrictCartier_exists hx C.f hh.1
  have hn := degree_of_section hx C (restrict_add ha (restrict_nat he' (n x))) hc'
    (hs x) (hg x _ he)
  rw [map_add, map_nsmul, nsmul_eq_mul, ← degree_cartier hx C ha, ← degree_cartier hx C he'] at hn
  exact hn.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.le_sup hxS))
      (ample_degree hx hh hc).le) _)

theorem bound_cartier (hx : IsNormal X.S) {H D : Divisor X} (hh : AmpleCartier π H)
    (hd : Cartier D) :
    ∃ M : ℝ, ∀ C : Curve X, C.Vertical π → |degree C D| ≤ M * degree C H := by
  obtain ⟨M, _, hm⟩ := bound_below hx hh hd
  obtain ⟨N, _, hn⟩ := bound_below hx hh (cartier_neg hd)
  refine ⟨max M N, fun C hc => ?_⟩
  obtain ⟨A,ha⟩ := restrictCartier_exists hx C.f hd
  have he := hn C hc
  rw [degree_cartier hx C (restrict_neg ha), map_neg, ← degree_cartier hx C ha] at he
  have hp := (ample_degree hx hh hc).le
  exact abs_le.mpr ⟨by linarith [hm C hc, mul_le_mul_of_nonneg_right (le_max_left M N) hp],
    by linarith [mul_le_mul_of_nonneg_right (le_max_right M N) hp]⟩

theorem bound_real (hx : IsNormal X.S) {H D : Divisor X} (hh : AmpleCartier π H)
    (hd : RCartier D) :
    ∃ M : ℝ, ∀ C : Curve X, C.Vertical π → |degree C D| ≤ M * degree C H := by
  obtain ⟨n,c,A,hA,e⟩ := hd
  choose M hm using fun i => bound_cartier hx hh (hA i)
  refine ⟨∑ i, |c i| * M i, fun C hc => ?_⟩
  choose B hB using fun i => restrictCartier_exists hx C.f (hA i)
  have h : Restricts C.f D (∑ i, c i • B i) := ⟨n,c,A,B,hB,e,rfl⟩
  rw [degree_value hx C h, map_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, smul_eq_mul, abs_mul, ← degree_cartier hx C (hB i), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm i C hc) (abs_nonneg _)
end BCHM.Session1
end
