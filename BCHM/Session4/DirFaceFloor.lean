module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirFaceOff
public import BCHM.Session4.DirFaceLine
import BCHM.Session4.DirCuts
import BCHM.Session4.DirTraceModel
import BCHM.Session4.DirSNC
import BCHM.Session4.DirAvoid
import BCHM.Session4.DirTail
import BCHM.Session4.ExDimension
import BCHM.Session4.ExPullback
import BCHM.Session2.ResolutionStalk
import BCHM.Session1.Linear
import BCHM.Adjunction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Persistent polarizations on prime normalizations suffice for all
negative tests contained in the reduced floor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 _root_.BCHM.Directed Strata
variable {k : Type u} [Field k] [IsAlgClosed k] {U X Y : Variety k}
  {S T : FaceModel U} {u : ℝ} {p : ℕ} [InductionBound.{u} p] [CharP k p]

theorem norm_proj {Z : Set X.S} (N : Normalization Z) : ProjectiveOver N.map := by
  have := N.closed
  have := N.finite
  have : AlgebraicGeometry.IsFinite N.map := by unfold Normalization.map; infer_instance
  exact ⟨Resolution.finiteProjective _,by rw [Normalization.map,Category.assoc,N.base,N.a.projective.2]⟩

theorem norm_over (a : Modification Y X) (hx : IsNormal X.S) {P : Prime X} {E : Prime Y}
    (he : a.f E.val = P.val) (M : Normalization E.locus) (N : Normalization P.locus) :
    ∃ b : Modification M.T N.T, M.map ≫ a.f = b.f ≫ N.map := by
  have hg : M.map (genericPoint M.T.S) = E.val := by
    have hcl := normalized_image M
    exact ((specializes_iff_mem_closure.mpr
      (hcl.subset (subset_closure rfl))).antisymm
        (specializes_iff_mem_closure.mpr (hcl.symm.subset (subset_closure rfl)))).eq.symm
  apply normalized_modification N M.normal _ (proj_comp (norm_proj M) a.projective)
    (by rw [Scheme.Hom.comp_apply,hg,he]; rfl)
  have hs := (Resolution.bijective_stalkMap a hx (M.map (genericPoint M.T.S))
    (by rw [hg,he,P.property])).2
  have := M.closed
  have := iso_stalk M.a (genericPoint M.T.S) (by rw [generic_image]; exact off_generic _)
  have hs' : Function.Surjective (M.map.stalkMap (genericPoint M.T.S)) := by
    rw [Normalization.map,Scheme.Hom.stalkMap_comp]
    exact (ConcreteCategory.bijective_of_isIso (M.a.f.stalkMap _)).2.comp (M.i.stalkMap_surjective _)
  rw [Scheme.Hom.stalkMap_comp]
  exact hs'.comp hs

def FloorBound (p : ℕ) [InductionBound.{u} p] (S : FaceModel U) (δ : ℝ) : Prop :=
  ∀ P : Prime S.s.X, S.s.B P = 1 →
    ∃ N : Normalization P.locus, Set.range N.map = P.locus ∧
      InScope p N.T ∧ Polar N.map S.s.π S.M δ

def OffBound (S : FaceModel U) (δ : ℝ) : Prop :=
  ∀ C : Curve S.s.X, C.Vertical S.s.π →
      ¬ Set.range C.f ⊆ FloorLocus S.s.B → degree C S.M ≠ 0 → δ ≤ degree C S.M

theorem initial_bound (hr : InScope p S.s.X) :
    ∃ δ, 0 < δ ∧ FloorBound p S δ ∧ OffBound S δ := by
  obtain ⟨m,hm,hM⟩ := weight S
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hoff : OffBound S (m : ℝ)⁻¹ := by
    intro C hv _ hn
    have hpos := lt_of_le_of_ne
      ((nefCurveCriterion _ S.s.proj (normal S) _ (nef S).1).mp (nef S) C hv) hn.symm
    obtain ⟨d,he⟩ := integralDegree (normal S) C _ hM
    rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul (normal S) C (nef S).1] at he
    have hd : (0 : ℤ) < d := by exact_mod_cast (he ▸ mul_pos hm' hpos)
    apply (inv_le_iff_one_le_mul₀' hm').mpr
    rw [he]
    exact_mod_cast (show (1 : ℤ) ≤ d by omega)
  have aux (I : Finset (Prime S.s.X)) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ (m : ℝ)⁻¹ ∧
      ∀ P ∈ I, S.s.B P = 1 →
        ∃ N : Normalization P.locus, Set.range N.map = P.locus ∧
          InScope p N.T ∧ Polar N.map S.s.π S.M δ := by
    induction I using Finset.induction_on with
    | empty => exact ⟨_,inv_pos.mpr hm',le_rfl,by simp⟩
    | @insert P I _ ih =>
      obtain ⟨δ,hδ,hle,h⟩ := ih
      by_cases hp : S.s.B P = 1
      · obtain ⟨N,hN,hp'⟩ := Directed.normalize P hr
        have hf : Set.range N.map ⊆ FloorLocus S.s.B :=
          fun _ hx => Set.mem_iUnion₂.mpr ⟨P,hp,hN.subset hx⟩
        obtain ⟨ε,hε,hp''⟩ := initial_polar (normal S) S.s.proj (semi S) N.map N.normal
          (norm_proj N) hf
        refine ⟨min δ ε,lt_min hδ hε,(min_le_left _ _).trans hle,fun Q hQ h1 => ?_⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact ⟨N,hN,hp',hp''.mono (min_le_right _ _)⟩
        obtain ⟨M,hM,hrM,hh⟩ := h Q hQ h1
        exact ⟨M,hM,hrM,hh.mono (min_le_left _ _)⟩
      refine ⟨δ,hδ,hle,fun Q hQ h1 => ?_⟩
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact (hp h1).elim
      exact h Q hQ h1
  obtain ⟨δ,hδ,hle,h⟩ := aux S.s.B.support
  exact ⟨δ,hδ,fun P hp => h P (Finsupp.mem_support_iff.mpr (hp.trans_ne one_ne_zero)) hp,
    fun C hv hC hn => hle.trans (hoff C hv hC hn)⟩

set_option maxHeartbeats 1000000 in
theorem floor_next (w : FaceStep S T u) (hr : InScope p S.s.X)
    {δ : ℝ} (hδ : 0 < δ) (h : FloorBound p S δ) : FloorBound p T δ := by
  intro Q hQ
  obtain ⟨E,hE⟩ := (w.b.primeOver (normal T) Q).exists
  let P : Prime S.s.X := ⟨w.a.f E.val, (wallMark (localWall w)).noExtraction E (by
    change Order.coheight (w.b.f E.val) = 1
    rw [hE,Q.property])⟩
  have hP : S.s.B P = 1 := (w.transform.1 E P Q rfl hE).symm.trans hQ
  obtain ⟨N,_,_,hp⟩ := h P hP
  obtain ⟨M,hM,hrM⟩ := Directed.normalize Q (range_next w hr)
  obtain ⟨R,_,_⟩ := Directed.normalize E (show InScope p w.W from
    ⟨hr.1,(dimensionOfModification w.a).trans_lt hr.2⟩)
  obtain ⟨a,ha⟩ := norm_over (P := P) (E := E) w.a (normal S) rfl R N
  obtain ⟨b,hb⟩ := norm_over w.b (normal T) hE R M
  have he : (a.f ≫ N.map) ≫ w.f.f = (b.f ≫ M.map) ≫ w.g.f := by
    rw [← ha,← hb,Category.assoc R.map w.a.f,Category.assoc R.map w.b.f,w.comm]
  refine ⟨M,hM,hrM,hp.transfer (normal T) M.normal R.normal (norm_proj M) T.s.proj
    (nef S).1 (nef T).1 hδ a b ?_ ?_⟩
  · rw [← w.«over».1,← w.«over».2]
    simpa only [Category.assoc] using congrArg (fun e : R.T.S ⟶ w.Z.S => e ≫ w.q) he
  intro C
  exact map_weight w R.normal C _ _
    (by rw [Category.assoc,Category.assoc,(norm_proj N).2,a.projective.2,C.overK])
    (by rw [Category.assoc,Category.assoc,(norm_proj M).2,b.projective.2,C.overK])
    (by simp only [Category.assoc] at he ⊢; rw [he])

set_option maxHeartbeats 1200000 in
theorem wall_nef (hp : p.Prime) (hr : InScope p S.s.X)
    (w : FaceStep S T u) (hu : 0 ≤ u) (h : LC S.s.K (S.s.B+u • S.s.C))
    {δ c : ℝ} (hc : 0 ≤ c) (hδ : 2 * p ≤ c * δ)
    (hf : FloorBound p S δ) (ho : OffBound S δ) :
    Nef S.s.π (S.s.D+u • S.s.C+c • S.M) := by
  let B := S.s.B+u • S.s.C
  have hy : LC S.s.K B := h
  have he : S.s.D+u • S.s.C = S.s.K+B := add_assoc _ _ _
  have hz (C : Curve S.s.X) (hv : C.Vertical S.s.π) (hn : degree C S.M = 0) :
      0 ≤ degree C (S.s.K+B) := by
    have hC : C.cls S.M = 0 := by simpa only [Curve.cls,ite_eq_left (nef S).1] using hn
    simpa only [he,Curve.cls,ite_eq_left hy.2.1.2.2] using w.nef C.cls (curve_mem hv) hC
  rw [he]
  refine nef_gap hp hr S.s.proj hy (nef S).1
    ((nefCurveCriterion _ S.s.proj (normal S) _ (nef S).1).mp (nef S)) hc hδ ?_
  intro C hv
  by_cases hn : degree C S.M = 0
  · right
    rw [linearDegree (normal S) C _ _ _ hy.2.1.2.2 (nef S).1,hn,mul_zero,add_zero]
    exact hz C hv hn
  by_cases hm : Set.range C.f ⊆ FloorLocus S.s.B
  · right
    obtain ⟨P,hP,hCP⟩ := Set.mem_iUnion₂.mp (hm (Set.mem_range_self (genericPoint C.T.S)))
    have hB : B P = 1 := le_antisymm (hy.2.bound P)
      (hP.symm.le.trans ((le_add_of_nonneg_right (smul_nonneg hu S.scaling.2)) P))
    obtain ⟨N,hN,hrN,hpol⟩ := hf P hP
    let A : PrimeNormalization P := ⟨N.V,N.T,N.i,N.closed,N.base,N.image,N.a,N.finite,N.normal⟩
    have hb : P.divisor + (B-P.divisor) = B := by abel
    obtain ⟨L,G,hG,hL⟩ := lcAdjunction hp hr.inRange S.s.K (B-P.divisor) (by rw [hb]; exact hy)
      (by simp [Prime.divisor,hB]) A
    have hres := restricts_adj (normal S) hG
    rw [hb] at hres
    apply corrected_on_image hp hrN S.s.proj (normal S) hy.2.1.2.2
      (nef S) hz (norm_proj N) hL hres hc hδ hpol C hv
    rw [hN]
    rintro _ ⟨x,rfl⟩
    exact ((genericPoint_specializes x).map C.f.continuous).mem_closed isClosed_closure hCP
  exact Or.inl (ho C hv hm hn)

theorem uniform_nef (hp : p.Prime) (s : ℕ → FaceModel U) (hd : InScope p (s 0).s.X)
    (u : ℕ → ℝ) (hm : Antitone u) (hpos : ∀ i, 0 < u i)
    (h : LC (s 0).s.K ((s 0).s.B+u 0 • (s 0).s.C))
    (w : ∀ i, FaceStep (s i) (s (i+1)) (u i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, Nef (s i).s.π ((s i).s.D+u i • (s i).s.C+c • (s i).M) := by
  obtain ⟨δ,hδ,hf,ho⟩ := initial_bound hd
  let c := 2 * (p : ℝ) / δ
  have hc : 0 < c := div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hp.pos)) hδ
  have hδ' : 2 * p ≤ c * δ := (div_mul_cancel₀ _ hδ.ne').ge
  have hstep (i : ℕ) :
      InScope p (s i).s.X ∧ FloorBound p (s i) δ ∧ OffBound (s i) δ ∧
        LC (s i).s.K ((s i).s.B+u i • (s i).s.C) := by
    induction i with
    | zero => exact ⟨hd,hf,ho,h⟩
    | succ i ih =>
      exact ⟨range_next (w i) ih.1,floor_next (w i) ih.1 hδ ih.2.1,
        gap_off_step hp (w i) (hpos i) ih.2.2.1,
        next_lc (w i) (hpos i) (hpos _).le (hm (Nat.le_succ _)) ih.2.2.2⟩
  refine ⟨c,hc,fun i => ?_⟩
  obtain ⟨hr,hf,ho,hl⟩ := hstep i
  exact wall_nef hp hr (w i) (hpos i).le hl hc.le hδ' hf ho

end BCHM.BPF.Face
end
