module

public import BCHM.Session4.DirLocal
import BCHM.Session4.Mobile
import BCHM.Session4.Lengths
import BCHM.Session5.Box
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical neighbourhoods of big klt boundaries. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

private theorem axes {E : Type u} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (c : E →ₗ[ℝ] (Fin n → ℝ)) (B : E) (R : E → Prop) (hb : R B)
    (h : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      ∃ G, R G ∧ ∀ j, c G j = c B j + if i = j then t else 0) :
    ∃ (V : Set (Fin n → ℝ)) (P : Finset E), IsOpen V ∧ c B ∈ V ∧ (∀ G ∈ P, R G) ∧
      ∀ x ∈ V, ∃ G ∈ convexHull ℝ (P : Set E), c G = x := by
  choose r hr ho using h
  let ε := fun i => r i / 2
  have hε (i) : 0 < ε i := half_pos (hr i)
  choose A hA ha using fun i => ho i (ε i) (by rw [abs_of_pos (hε i)]; exact half_lt_self (hr i))
  choose D hD hd using fun i => ho i (-(ε i)) (by rw [abs_neg,abs_of_pos (hε i)]; exact half_lt_self (hr i))
  let P := insert B (Finset.univ.image A ∪ Finset.univ.image D)
  let f (x : Fin n → ℝ) (i : Fin n) := |x i - c B i| / ε i
  let V := {x : Fin n → ℝ | ∑ i, f x i < 1}
  refine ⟨V,P,isOpen_lt ?_ continuous_const,?_,?_,?_⟩
  · exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).abs.div_const _
  · simp [V,f]
  · intro G hG
    rcases Finset.mem_insert.mp hG with rfl|hG
    · exact hb
    rcases Finset.mem_union.mp hG with hG|hG
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hG; exact hA i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hG; exact hD i
  · intro x hx
    let M (i : Fin n) := if c B i ≤ x i then A i else D i
    let F : Option (Fin n) → E := fun o => o.elim B M
    let w : Option (Fin n) → ℝ := fun o => o.elim (1 - ∑ i, f x i) (f x)
    refine ⟨∑ i, w i • F i, mem_convexHull_of_exists_fintype w F ?_ ?_ ?_ rfl, ?_⟩
    · intro o
      cases o with
      | none => exact sub_nonneg.mpr (le_of_lt hx)
      | some i => exact div_nonneg (abs_nonneg _) (hε i).le
    · simp [Fintype.sum_option,w]
    · intro o
      cases o with
      | none => exact Finset.mem_insert_self ..
      | some i =>
        apply Finset.mem_insert_of_mem
        change M i ∈ _
        unfold M
        split
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · funext j
      have he (i : Fin n) : f x i * c (M i) j =
          f x i * c B j + if i = j then x i - c B i else 0 := by
        by_cases hij : i = j
        · subst i
          by_cases h' : c B j ≤ x j
          · simp only [M,ite_eq_left h',ha,ite_true,mul_add]
            rw [show f x j = (x j-c B j)/ε j by simp [f,abs_of_nonneg (sub_nonneg.mpr h')]]
            rw [div_mul_cancel₀ _ (hε j).ne']
          · simp only [M,ite_eq_right h',hd,ite_true,mul_add]
            rw [show f x j = -(x j-c B j)/ε j by
              simp [f,abs_of_neg (sub_neg.mpr (lt_of_not_ge h'))]]
            rw [mul_neg,div_mul_cancel₀ _ (hε j).ne',neg_neg]
        · unfold M
          split <;> simp [ha,hd,hij]
      rw [Fintype.sum_option,map_add,map_smul,map_sum]
      change ((1 - ∑ i, f x i) • c B + ∑ i, c (f x i • M i)) j = x j
      simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,map_smul,smul_eq_mul,he,
        Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      ring

theorem dlt_of_klt [IsAlgClosed k] {K B : Divisor X} (h : KltPair K B) :
    Dlt K B := by
  refine ⟨Session4.lcOfKlt h,⊥,fun _ hx => (show False from hx).elim,?_⟩
  rintro T ht a E ⟨L,hl,hp,he⟩
  obtain ⟨M,hm,hq,hlt⟩ := h.2.2 T ht a
  have heq := (canonicalLift a h.1.1 ht K h.1.2.1).unique ⟨hm,hq⟩ ⟨hl,hp⟩
  subst M
  obtain ⟨d,hd,hlt⟩ := hlt E
  rw [hd.unique he h.1.1,sub_zero] at hlt
  exact (lt_irrefl _ hlt).elim

private theorem reserve [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hf : QFactorial X) {K B : Divisor X} (h : KltPair K B) (hb : Big π B) :
    ∃ C A, KltPair K C ∧ Ample π A ∧ C + A = B := by
  obtain ⟨A,ha,hle⟩ := hb
  let F := B-A
  have hF : 0 ≤ F := sub_nonneg.mpr hle
  obtain ⟨δ,hδ,hd⟩ := kltSmallAddition hp K B F h (realCartierOfFactorial hf _) hF
  have hk := hd δ hδ.le le_rfl
  have ht := add_pos one_pos hδ
  let t := (1+δ)⁻¹
  have hle' : t ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right hδ.le)
  refine ⟨t • (B+δ • F),(δ*t) • A,Session5.kltDown hf hk
    (smul_nonneg (inv_pos.mpr ht).le hk.2.1) (smul_le_of_le_one_left hk.2.1 hle'),
    Session4.ampleScale ha (mul_pos hδ (inv_pos.mpr ht)),?_⟩
  rw [smul_add,smul_smul,show δ*t = t*δ from mul_comm _ _]
  dsimp [F]
  rw [smul_sub,add_assoc,sub_add_cancel,← add_smul,← mul_one_add,
    show t*(1+δ) = 1 from inv_mul_cancel₀ ht.ne',one_smul]


theorem boundary_box [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hf : QFactorial X) (K B : Divisor X)
    (h : KltPair K B) (hb : Big π B) (c : CartierCoordinates π) :
    ∃ (V : Set (Fin c.rank → ℝ)) (P : Finset (Divisor X)),
      IsOpen V ∧ c.coord (K+B) ∈ V ∧
      (∀ G ∈ convexHull ℝ (P : Set (Divisor X)), KltPair K G ∧ Big π G) ∧
      ∀ x ∈ V, ∃ G ∈ convexHull ℝ (P : Set (Divisor X)), c.coord (K+G) = x := by
  obtain ⟨C,A,hk,ha,hca⟩ := reserve hp hf h hb
  let R := fun G : Divisor X => KltPair K G ∧ Big π G
  have hax : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      ∃ G, R G ∧ ∀ j, c.coord G j = c.coord B j + if i = j then t else 0 := by
    intro i
    obtain ⟨ε,hε,ho⟩ := ampleOpen π hπ h.1.1 A (c.basis i) ha (realCartier (c.cartier i))
    refine ⟨ε,hε,fun t ht => ?_⟩
    let s : Stage U := ⟨X,π,hπ,hf,K,C,A+t • c.basis i,dlt_of_klt hk⟩
    obtain ⟨G,hg,hbg,he⟩ := positive_representative hp s hk (ho t ht) 1 one_pos
    change RelLinEq π (K+G) ((K+C) + (1:ℝ) • (A+t • c.basis i)) at he
    rw [one_smul,← add_assoc,add_assoc K,hca] at he
    have hn := numericalOfLinear _ hπ h.1.1 _ _ he
    have hcoord := (c.detects _ _ (realCartierOfFactorial hf _) (realCartierOfFactorial hf _)).mp hn
    rw [map_add,map_add,map_add,map_smul,add_assoc,add_left_cancel_iff] at hcoord
    exact ⟨G,⟨hg,hbg⟩,fun j => by simp [hcoord,c.independent]⟩
  obtain ⟨V,P,ho,hv,hP,hs⟩ := axes c.coord B R ⟨h,hb⟩ hax
  refine ⟨{x | x - c.coord K ∈ V},P,ho.preimage (continuous_id.sub continuous_const),?_,?_,?_⟩
  · change c.coord (K+B) - c.coord K ∈ V
    rwa [map_add,add_sub_cancel_left]
  · exact fun G hG => ⟨convexHull_min (fun D hD => (hP D hD).1) (klt_convex hf K) hG,
      convexHull_min (fun D hD => (hP D hD).2) (big_convex hπ h.1.1) hG⟩
  · intro x hx
    obtain ⟨G,hG,he⟩ := hs _ hx
    exact ⟨G,hG,by rw [map_add,he,add_sub_cancel]⟩


private theorem movable_of_ample [IsAlgClosed k] (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) {D : Divisor X} (ha : Ample π D) : Movable π D := by
  refine ⟨ampleReal ha,fun A hA => ?_⟩
  have hnef : Nef π D := by
    apply (nefCurveCriterion π hπ hx D (ampleReal ha)).mpr
    intro C hv
    have hn : 0 ≤ C.cls D := by
      by_cases h0 : C.cls = 0
      · simp [h0]
      · exact ((ampleConeCriterion _ hπ hx _ (ampleReal ha)).mp ha C.cls (curve_mem hv) h0).le
    simpa only [Curve.cls,ite_eq_left (ampleReal ha)] using hn
  have hh := hnef.2 _ hA 1 one_pos
  rw [one_smul] at hh
  obtain ⟨n,c,L,hl,eq⟩ := hh
  refine ⟨n+1,c,L,fun i => ⟨(hl i).1.le,Session4.mobileAmple hx (hl i).2⟩,?_⟩
  rw [eq]
  exact ⟨by rw [sub_self]; exact realZero,fun C _ => by rw [sub_self,degree_zero hx]⟩

private theorem ample_of_numerical [IsAlgClosed k] (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hf : QFactorial X) {D G : Divisor X}
    (hn : NumEq π D G) (ha : Ample π G) : Ample π D := by
  have hd := realCartierOfFactorial hf D
  have hg := ampleReal ha
  apply (ampleConeCriterion π hπ hx D hd).mpr
  intro α hα hne
  rw [cone_eq hd hg (fun _ hv => degree_eq hx hd hg hn hv) hα]
  exact (ampleConeCriterion π hπ hx _ hg).mp ha α hα hne

open Filter
open scoped Topology

/-- A marked nef cone meeting an open set supplies an ample class in the
same open set. A boundary representing that class is movable downstairs. -/
theorem ample_meeting [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hf : QFactorial X) (c : CartierCoordinates π)
    (V : Set (Fin c.rank → ℝ)) (ho : IsOpen V) (K : Divisor X) (P : Finset (Divisor X))
    (h : ∀ x ∈ V, ∃ G ∈ convexHull ℝ (P : Set (Divisor X)), c.coord (K+G) = x)
    (φ : BirationalContraction π) (hs : SmallFactorial φ)
    (D : Divisor X) (hd : c.coord D ∈ V) (hn : NefOn φ D) :
    ∃ G ∈ convexHull ℝ (P : Set (Divisor X)), Movable π (K+G) ∧
      ∃ B, TransformsTo φ (K+G) B ∧ Ample φ.ρ B := by
  obtain ⟨L,hl,hL⟩ := hn
  obtain ⟨A,ha⟩ := ample_exists φ.projective φ.normal
  let ψ : BirationalContraction φ.ρ :=
    ⟨X,hx,π,hπ,φ.W,φ.normalW,φ.b,φ.a,φ.overBase.symm,hs.1⟩
  obtain ⟨H,hH,_⟩ := transformUnique φ.normal ψ A
  have hcont : Continuous (fun t : ℝ => c.coord D + t • c.coord H) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, c.coord D + t • c.coord H ∈ V :=
    (hcont.continuousAt.eventually (ho.mem_nhds (by simpa using hd))).filter_mono
      nhdsWithin_le_nhds
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (hpos.and hmem).exists
  obtain ⟨G,hG,he⟩ := h _ ht'
  obtain ⟨B,hB,_⟩ := transformUnique hx φ (K+G)
  have he' : TransformsTo φ (D+t • H) (L+t • A) := by
    intro E P Q hp hq
    simp only [Finsupp.add_apply,Finsupp.smul_apply,hl E P Q hp hq]
    rw [show H P = A Q from hH E Q P hq hp]
  have hnum := smallNumerical π hπ hx φ hs.1 hf hs.2 _ _ _ _ hB he'
  have ha' : Ample φ.ρ B := by
    apply ample_of_numerical φ.projective φ.normal hs.2 (hnum.1.mp ?_) (hL.2 _ ha t ht)
    exact (c.detects _ _ (realCartierOfFactorial hf _) (realCartierOfFactorial hf _)).mpr
      (by rw [he,map_add c.coord D,map_smul])
  exact ⟨G,hG,hnum.2.mpr (movable_of_ample φ.projective φ.normal ha'),B,hB,ha'⟩
end BCHM.Directed
end
