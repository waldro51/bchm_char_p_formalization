module

public import BCHM.Session5.LateBound
public import BCHM.Session5.Traces
import BCHM.Session5.DesMixed
import BCHM.Session5.MovDegrees
import BCHM.Session5.MovConcavity
import BCHM.Session5.MovCovers
import BCHM.Session1.Linear
import BCHM.Session1.ProjectiveAmple

/-! A vanishing limit of mixed degrees forces the limiting class on
the normalized fibre of the late model to be numerically trivial. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.GeneralFibre
open Session1 Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Y W F G Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}

lemma twoTermLimit (hf : IsNormal F.S) (pf : IsHProjective F.toSpec)
    {n : ℕ} (I : IntersectionForm F (n+1)) {H : Divisor F} (hh : AbsAmple H)
    (ch : Cartier H) {e : F.S ⟶ W.S} (he : e ≫ W.toSpec = F.toSpec) (hw : IsNormal W.S)
    {D B : Divisor W} {R A : Divisor F} (hr : Restricts e D R) (ha : Restricts e B A)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (d : ℕ → ℝ) (hd : Tendsto d atTop (𝓝 0))
    (hb : ∀ i, ∃ E, Restricts e (D + t i • B) E ∧ 0 ≤ E ∧ q I E H ≤ d i) :
    AbsTrivial R := by
  choose E hE hpos hq using hb
  let L : Fin 2 → Divisor F := ![R,A]
  let f : ℕ → Fin 2 → ℝ := fun i => ![1,t i]
  let g : Fin 2 → ℝ := ![1,0]
  have hc (j : Fin 2) : RCartier (L j) := by
    fin_cases j
    · exact tgt hr
    · exact tgt ha
  have hl (j : Fin 2) : Tendsto (fun i => f i j) atTop (𝓝 (g j)) := by
    fin_cases j
    · exact tendsto_const_nhds
    · exact ht
  have hdeg (i : ℕ) (C : Curve F) : degree C (∑ j, f i j • L j) = degree C (E i) := by
    simpa [Fin.sum_univ_two,f,L] using
      sourceDegree hf hw he (restrictLinear hr ha (t i)) (hE i) C
  have h := liftLimit hf pf I hh ch L hc Finset.univ f g hl E (fun i => tgt (hE i))
    hpos hdeg d hd hq
  simp only [Fin.sum_univ_two,g,L,Matrix.cons_val_zero,Matrix.cons_val_one,one_smul,
    zero_smul,add_zero] at h
  exact zeroMixedEffective hf pf I R H hh (tgt hr) h.1 h.2

lemma ampleCartierExists (hf : IsNormal F.S) (pf : IsHProjective F.toSpec) :
    ∃ H : Divisor F, AbsAmple H ∧ Cartier H := by
  obtain ⟨H,ha,_⟩ := effectiveAmple hf (absoluteProjective pf)
  exact ⟨H,⟨_,absoluteMap F,inferInstanceAs (IsIso (𝟙 (Spec (.of k)))),
    absoluteProjective pf,ampleOfCartier ha⟩,ha.1⟩

lemma amplePlusNef (hf : IsNormal F.S) {A B : Divisor F}
    (ha : AbsNef A) (hb : AbsAmple B) : AbsAmple (A+B) := by
  obtain ⟨U,f,hi,hf',hb⟩ := hb
  have hn := (nefCurveCriterion f hf' hf _ ha.1).mpr (fun C _ => ha.2 C)
  exact ⟨U,f,hi,hf',by simpa using hn.2 _ hb 1 one_pos⟩

set_option maxHeartbeats 1200000 in
lemma lateLimit (S : MovingSequence P) (j : ℕ)
    (hs : ∀ i ≥ j, Lost (S.T i).φ = Lost (S.T j).φ)
    (v : Modification W (S.T j).φ.W) (B : Modification W (S.T j).φ.Y)
    (hB : v.f ≫ (S.T j).φ.b.f = B.f)
    {e : F.S ⟶ W.S} (he : ProjectiveOver e) (hf : IsNormal F.S) (pf : IsHProjective F.toSpec)
    (hv : ∀ x y : F.S, π ((v.f ≫ (S.T j).φ.a.f) (e x)) = π ((v.f ≫ (S.T j).φ.a.f) (e y)))
    (m : Modification F G) (hg : IsNormal G.S) (pg : IsHProjective G.toSpec)
    (g : G.S ⟶ (S.T j).φ.Y.S) (hk : g ≫ (S.T j).φ.Y.toSpec = G.toSpec) (hmg : e ≫ B.f = m.f ≫ g)
    (hu : ∀ i, ∃ (Y : Variety k) (b : Modification Y W) (c : Modification Y (S.T i).φ.W),
      IsNormal Y.S ∧ b.f ≫ (v.f ≫ (S.T j).φ.a.f) = c.f ≫ (S.T i).φ.a.f ∧
      (∀ x : F.S, Order.coheight x ≤ 1 → IsoAt b.f (e x)) ∧
      (∀ x : G.S, Order.coheight x ≤ 1 → IsoAt (chainMod b B).f (g x)))
    (hnull : ∀ A : Divisor F, AbsAmple A → ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ i, MixedDegree (S.total i) (e ≫ v.f ≫ (S.T j).φ.a.f) A (d i)) :
    ∃ R, Restricts g (S.T j).D R ∧ AbsTrivial R := by
  let φ := (S.T j).φ
  obtain ⟨H,hh,ch⟩ := ampleCartierExists hg pg
  obtain ⟨A,ha,_,_⟩ := pullbackExists hg hf m _ (realCartier ch)
  obtain ⟨M,hm,_⟩ := ampleCartierExists hf pf
  have ham := amplePlusNef hf (nefPull hg hf m hh ha) hm
  obtain ⟨d,hd,hD⟩ := hnull _ ham
  have dim : ∃ n : ℕ, topologicalKrullDim G.S = (n+1 : ℕ) := by
    obtain ⟨T,u,_,_,_,n,I,_⟩ := hD 0
    exact ⟨n,(modelDimension (chainMod u m)).symm.trans I.dimension⟩
  obtain ⟨n,hn⟩ := dim
  obtain ⟨I⟩ := intersectionExists hg pg _ hn
  obtain ⟨R,hr,_⟩ := fibreRestriction φ.normal g (realCartierOfFactorial (S.T j).model.1 (S.T j).D)
  obtain ⟨L,hl,_⟩ := fibreRestriction φ.normal g (realCartierOfFactorial (S.T j).model.1 (S.T j).H)
  let p : ℕ → ℕ := fun i => j + i
  have hp : Tendsto p atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_left i j) tendsto_id
  refine ⟨R,hr,twoTermLimit hg pg I hh ch hk φ.normal hr hl (S.t ∘ p) (S.tends.comp hp)
    (d ∘ p) (hd.comp hp) (fun i => ?_)⟩
  have hk' : (e ≫ v.f ≫ φ.a.f) ≫ X.toSpec = F.toSpec := by
    rw [Category.assoc,Category.assoc,φ.a.projective.2,v.projective.2,he.2]
  obtain ⟨d',hle,h'⟩ := mixedBelow _ P.projective hk' hv hf pf m hg hh ha hm ham (hD (p i))
  obtain ⟨Y,b,c,hy,h,hi,hi'⟩ := hu (p i)
  obtain ⟨E,hE,hpos,hq⟩ := stableBound S (hs (p i) (Nat.le_add_right j i))
    v B hB b c hy h he hf pf hi hv m hg pg g hmg hi' I hh ch ha h'
  exact ⟨E,hE,hpos,hq.trans hle⟩

end BCHM.NV.GeneralFibre
end
