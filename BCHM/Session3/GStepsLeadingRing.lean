module

public import BCHM.Session3.GStepsComparedMark
import BCHM.Session3.CharacterCharts
import BCHM.Session2.Shifts
import Mathlib.Tactic.Abel

/-! The ring of all functions with poles confined to the exceptional
direction, and its additive assignment of effective shifts. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y : Chart T}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup}

attribute [local instance] Variety.scalars

theorem complement_algebra (Y : Chart T) :
    ∃ A : Subalgebra k T.F, (A : Set T.F) = Y.C := by
  have := Y.affine
  have hw := Y.data.2.2.2.2.2.2.1.2.1
  let e := Y.a.pull.trans Y.ι.symm
  let j := algebraMap k T.F
  have hj (t : k) : e (scalar Y.W t) = j t :=
    Y.ι.symm_apply_eq.mpr ((Y.a.pull_constants t).trans (Y.const t).symm)
  obtain ⟨D,hD,h,-⟩ := Session3.Descent.complement_charts hw e j hj Y.D
  have he : (D : Set T.F) = Y.C := by
    rw [hD]
    ext x
    change (x = 0 ∨ _) ↔ (Y.ι x = 0 ∨ _)
    rw [map_eq_zero_iff _ Y.ι.injective]
    rfl
  have hm (c : k) : j c ∈ D := h.contains ⟨Session3.Descent.baseMap Y.W c,hj c⟩
  exact ⟨{ D.toSubsemiring with algebraMap_mem' := hm },he⟩

theorem residual_of_complement {f : T.F} (h : f ∈ Y.C) (hf : f ≠ 0) :
    ∃ M, Residual Y f M := by
  have hx := Y.data.2.1.1.2.1.1
  have hw := Y.data.2.2.2.2.2.2.1.2.1
  have hs := Y.data.2.2.2.2.2.1
  have hn := (map_ne_zero Y.ι).mpr hf
  obtain ⟨F,hF,-⟩ := principalExists _ hn
  let M := F-Y.v f • Y.S.divisor
  refine ⟨M,fun P => ?_,by rw [show M + Y.v f • Y.S.divisor = F from sub_add_cancel _ _]; exact hF⟩
  by_cases he : P = Y.S
  · subst P; simp [M,hF.2,Chart.v,Prime.divisor]
  let Q : Prime Y.W := ⟨Y.a.f P.val,hs P⟩
  have hQ : Q ≠ Y.D := by
    intro e
    exact he ((Y.a.primeOver hw Y.D).unique (congrArg Subtype.val e) Y.image)
  have hp := (h.resolve_left hn) Q hQ
  rw [← Y.a.ord_pull hw hx P Q rfl,RingEquiv.apply_symm_apply] at hp
  simpa [M,hF.2,Prime.divisor,Finsupp.single_apply,Ne.symm he] using
    (show (0:ℝ) ≤ (ord P (Y.ι f):ℝ) by exact_mod_cast hp)

theorem residual_unique {f : T.F} {D E : Divisor Y.Y}
    (h : Residual Y f D) (h' : Residual Y f E) : D = E :=
  add_right_cancel (show D + Y.v f • Y.S.divisor = E + Y.v f • Y.S.divisor from
    Finsupp.ext fun P => (h.2.2 P).trans (h'.2.2 P).symm)

structure Transform (V : Target C.setup) where
  G : T.F → Divisor V.T
  M : T.F → Divisor Y.Y
  residual : ∀ f ∈ Y.C, f ≠ 0 → Residual Y f (M f)
  positive : ∀ f ∈ Y.C, f ≠ 0 → 0 ≤ G f
  mark : ∀ f ∈ Y.C, f ≠ 0 → marked V (G f)
  shift : ∀ f ∈ Y.C, f ≠ 0 → Shifted V (M f) (-(ord Y.S (Y.ι f):ℚ)) (G f)

theorem transform_exists (hc : FullComparison p V) : Nonempty (Transform V) := by
  choose! M hM using fun f => @residual_of_complement k _ T Y f
  choose! G he hm hs using fun f hf h0 => shifted_residual_exact hc (hM f hf h0)
  exact ⟨⟨G,M,hM,he,hm,hs⟩⟩

theorem Transform.compatible (R : Transform V) {f : T.F} {M : Divisor Y.Y}
    {H : Divisor C.N.T} (hf : f ∈ Y.C) (hM : Residual Y f M)
    (hp : ProperRestriction C.N.ν M H) : Related V H (R.G f) (-Y.v f) := by
  have hn := (map_ne_zero Y.ι).mp hM.2.1
  have hs := R.shift f hf hn
  rw [residual_unique (R.residual f hf hn) hM] at hs
  simpa only [Chart.v,Rat.cast_neg,Rat.cast_intCast] using Related.shift hs hp

theorem Transform.add (R : Transform V) {f g : T.F} (hf : f ∈ Y.C)
    (hg : g ∈ Y.C) (hfg : f*g ∈ Y.C) (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    R.G (f*g) = R.G f + R.G g := by
  have hM := R.residual f hf hf0
  have hN := R.residual g hg hg0
  have he : ord Y.S (Y.ι (f*g)) = ord Y.S (Y.ι f) + ord Y.S (Y.ι g) := by
    rw [map_mul,ord,Scheme.ord_mul hM.2.1 hN.2.1]
    rfl
  have hm : Residual Y (f*g) (R.M f + R.M g) := by
    refine ⟨add_nonneg hM.1 hN.1,?_⟩
    rw [show Y.v (f*g) = Y.v f + Y.v g by simp only [Chart.v,he,Int.cast_add],
      add_smul,add_add_add_comm,map_mul]
    exact principalMul hM.2 hN.2
  have h := corresponding (R.shift _ hfg (mul_ne_zero hf0 hg0))
  rw [residual_unique (R.residual _ hfg (mul_ne_zero hf0 hg0)) hm,he] at h
  have hz : Corresponds V 0 0 :=
    ⟨1,1,1,one_pos,by rw [one_smul]; exact principalUnit,restrictUnit _,
      by rw [one_smul,map_one]; exact principalUnit⟩
  have hs := (corresponding (R.shift f hf hf0)).sub (hz.sub (corresponding (R.shift g hg hg0)))
  simp only [Rat.cast_neg,Rat.cast_intCast,Rat.cast_add,Int.cast_add,zero_sub,sub_neg_eq_add,neg_smul,
    add_smul] at hs h
  exact add_right_cancel (show R.G (f*g) + ((ord Y.S (Y.ι f):ℝ) • V.H +
      (ord Y.S (Y.ι g):ℝ) • V.H) = R.G f + R.G g +
      ((ord Y.S (Y.ι f):ℝ) • V.H + (ord Y.S (Y.ι g):ℝ) • V.H) by
    rw [add_add_add_comm (R.G f) (R.G g)]
    apply h.unique
    rw [add_add_add_comm (R.M f) (R.M g)]
    exact hs)

end BCHM.Graphs.SystemGap
end
