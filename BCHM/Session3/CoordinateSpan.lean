module

public import BCHM.Session3.CoordinateGraph
import BCHM.Session3.ZeroSlopes
import BCHM.Session3.ValRegular
import BCHM.Session4.ExPullback
import BCHM.Session2.ResolutionProduct
import BCHM.Session2.ResolutionStalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! The exceptional divisors over W span the relative numerical space
over the coordinate graph. Its polarization pushes to a positive multiple
of S. This accounts for the single remaining direction over W. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session4
variable {k : Type u} [Field k] {X W M : Variety k}
  {a : Modification X W} {K B : Divisor X} {S : Prime X}
  {D : Prime W} {F : Finset X.F}

theorem CoordinateGraph.off_pole (R : CoordinateGraph a D F) (hw : IsNormal W.S)
    (Q : Prime R.Z) (P : Prime W) (h : R.b.f Q.val = P.val) (hp : P ≠ D) :
    R.H Q = 0 := by
  have h1 : IsSection R.H ⊤ 1 1 := by simpa using R.sections _ R.one
  have h0 := (unroundedSectionTest _ _ _ _ one_ne_zero).mp h1 Q trivial
  simp [ord,Scheme.ord_one] at h0
  obtain ⟨f,hf,hf0,U,hu,he⟩ := R.covers Q.val
  have ht := he Q hu
  rw [Nat.cast_one,one_mul,R.b.ord_pull hw R.normal Q P h] at ht
  have hn : 0 ≤ ord P (a.pull.symm f) :=
    ((R.good hf).resolve_left (fun h' => hf0 (by simp [h']))) P hp
  have hn' : 0 ≤ (ord P (a.pull.symm f) : ℝ) := Int.cast_nonneg hn
  linarith

theorem CoordinateGraph.push_polarization (R : CoordinateGraph a D F)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (hs : Small a) (hD : a.f S.val = D.val)
    (c : Modification M X) (d : Modification M R.Z) (he : c.f ≫ a.f = d.f ≫ R.b.f)
    {H : Divisor M} (hh : PushesTo d H R.H) : ∃ m : ℝ, 0 < m ∧ PushesTo c H (m • S.divisor) := by
  have eq (P : Prime X) (J : Prime M) (hj : c.f J.val = P.val) :
      R.b.f (d.f J.val) = a.f P.val := by
    change (d.f ≫ R.b.f) J.val = _
    rw [← he,Scheme.Hom.comp_apply,hj]
  have ht (P : Prime X) (J : Prime M) (hj : c.f J.val = P.val) :
      Order.coheight (d.f J.val) = 1 :=
    Resolution.coheight_one R.b hw _ (by rw [eq P J hj]; exact hs P)
  obtain ⟨J,hj⟩ := (c.primeOver hx S).exists
  refine ⟨H J,?_,fun P I hi => ?_⟩
  · let Q : Prime R.Z := ⟨_, ht S J hj⟩
    rw [hh Q J rfl]
    exact R.pole Q ((eq S J hj).trans hD)
  · by_cases h : P = S
    · subst P
      rw [(c.primeOver hx S).unique hi hj]
      simp [Prime.divisor]
    let Q : Prime R.Z := ⟨_,ht P I hi⟩
    let P' : Prime W := ⟨_,hs P⟩
    have hp : P' ≠ D := fun e => h ((a.primeOver hw D).unique (congrArg Subtype.val e) hD)
    rw [hh Q I rfl,R.off_pole hw Q P' (eq P I hi) hp]
    simp [Prime.divisor,Ne.symm h]

theorem exceptional_expansion {r : ℕ} (c : Modification M X) (E : Fin r → Prime M)
    (he : Enumerates c E) (L : Divisor M) (hl : PushesTo c L 0) :
    L = ∑ i, L (E i) • (E i).divisor := by
  ext Q
  rw [Finsupp.finsetSum_apply]
  by_cases h : Q ∈ Set.range E
  · obtain ⟨i,rfl⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [Prime.divisor]
    · intro j _ hne
      have hne' : E j ≠ E i := fun e => hne (he.1 e)
      simp [Prime.divisor,hne']
    · simp
  have ho : Order.coheight (c.f Q.val) = 1 := by_contra fun h' => h ((he.2 Q).mpr h')
  rw [hl ⟨_,ho⟩ Q rfl,Finsupp.zero_apply]
  symm
  exact Finset.sum_eq_zero fun i _ => by
    have hn : E i ≠ Q := fun e => h ⟨i,e⟩
    simp [Prime.divisor,hn]

theorem CoordinateGraph.spanning [IsAlgClosed k] (R : CoordinateGraph a D F)
    (ha : NegativeFloor a K S B) (hD : a.f S.val = D.val)
    (c : Modification M X) (d : Modification M R.Z) (he : c.f ≫ a.f = d.f ≫ R.b.f)
    (hm : Regular M) {r : ℕ} (E : Fin r → Prime M)
    (hE : Enumerates (Resolution.compose a c) E) : Spanning d E := by
  obtain ⟨hf,hplt,_,_,_,hs,hc,hr,hneg,_⟩ := ha
  have hx := hplt.1.2.1.1
  have rc := realCartierOfFactorial hf
  have hh := Session1.realCartier R.ample.1
  obtain ⟨H,hH,_,hH'⟩ := pullbackExists R.normal hm.normal d R.H hh
  obtain ⟨m,hpos,hpush⟩ := R.push_polarization hx hc.2.1 hs hD c d he hH'
  obtain ⟨C,_,hn,hzero⟩ := Session3.Zero.negative_test a hx hf hr
  have hne := (hn _ hneg).ne
  intro L _
  obtain ⟨U,hu,_⟩ := pushforwardUnique c hx hm.normal L
  let t := degree C U / degree C S.divisor
  have htriv : NumEq a.f (U - t • S.divisor) 0 := by
    apply hzero
    rw [degreeSub hx C (rc _) (rc _),Session1.degree_smul hx C (rc _)]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hne).symm
  rw [NumEq,sub_zero] at htriv
  obtain ⟨A,hA,_,hA'⟩ := pullbackExists hx hm.normal c _ htriv.1
  let V := L - (t/m) • H - A
  have hV : PushesTo (Resolution.compose a c) V 0 := by
    intro P J hj
    let Q : Prime X := ⟨c.f J.val,Resolution.coheight_one a hc.2.1 _
      (by change a.f (c.f J.val) = P.val at hj; rw [hj]; exact P.property)⟩
    unfold V
    rw [Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.smul_apply,hu Q J rfl,
      hpush Q J rfl,hA' Q J rfl,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ hpos.ne',sub_self]
    rfl
  refine ⟨fun i => V (E i),?_⟩
  rw [← exceptional_expansion _ _ hE V hV,NumEq,
    show L - V = A + (t/m) • H by unfold V; abel]
  refine ⟨hm.realCartier _,fun T hv => ?_⟩
  rw [linearDegree hm.normal T _ _ _ (hm.realCartier _) (hm.realCartier _),
    degreePullConstant d R.normal hm.normal T hv hh hH,mul_zero,add_zero]
  by_cases h : T.Vertical c.f
  · exact degreePullConstant c hx hm.normal T h htriv.1 hA
  unfold Curve.Vertical at h
  push Not at h
  rw [degreePullNonconstant c hx hm.normal T h htriv.1 hA]
  apply htriv.2
  intro x y
  change (c.f ≫ a.f) (T.f x) = (c.f ≫ a.f) (T.f y)
  rw [he]
  exact congrArg R.b.f (hv x y)

end BCHM.Graphs
end
