module
import BCHM.Session3.ValExclude
import BCHM.Session3.ValDiagonal
public import BCHM.Session3.GenericMarked
public import BCHM.Session3.GenericStrict
public import BCHM.Session3.GenericPerturb
import BCHM.Session3.GenericSaturation
public import BCHM.GraphsSteps
public import BCHM.Session3.CharacterCharts
import Mathlib.Tactic.Linarith

/-! Isolation on the generic scheme. The diagonal extraction retains
triviality on the coordinate ring of the smooth base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
variable {T : Variety k} {Z : Chart T}

namespace WideTower

structure ResidualFacts (T : Variety k) : Prop where
  fixed (W : Chart T) : W.Q W.v W.q
  restore (W : Chart T) : ∃ f ∈ W.C, W.v f = -1
  weight {W : Chart T} {u : T.F → ℝ} {d : ℝ} : W.Q u d → Weight T u
  nonnegative {W : Chart T} {u : T.F → ℝ} {d : ℝ} : W.Q u d → NonnegativeOn W.A u
  cluster {Z : Chart T} (R : WideTower Z) :
    ∃ v : T.F → ℝ, MapClusterPt v atTop R.orderAt ∧ (R.Y 0).Q v 1 ∧
      NonnegativeOn (R.Y 0).C v ∧
      (∀ i, idealOrder (R.I i) v = 1/(R.c 0:ℝ)) ∧
      (∀ i, v (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0)) ∧
      ∀ i, (R.P i).AtPoint v
  equality : EqualityInput T
  smooth {X : Variety k} {K : Divisor X} : IsCanonical K → Regular X →
    ∀ {J : Prime X}, SmoothPrime J → SubLC K J.divisor
  dilute {X : Variety k} : Regular X → ∀ J : Prime X, SmoothPrime J → DilutesAt J
  perturb : ∀ c η C L b g u m n d : ℝ, 0 < c → 0 < η →
      0 < u → 0 < m → 0 < n → n*u = m/c → d ≤ n*g →
      η*b ≤ (C+η)*L + (η/m)*d → -c*(1+C/η)*u*L ≤ g-c*u*b

lemma ResidualFacts.sampleFacts (F : ResidualFacts T) : SampleFacts T := by
  refine ⟨F.fixed,F.restore,F.weight,F.nonnegative,?_⟩
  intro Z D
  obtain ⟨v,hv,hq,hc,_,hf,hat⟩ := F.cluster D
  exact ⟨v,hv,hq,hc,hf,hat⟩


theorem map_residue {M : Variety k} (A : Subring T.F) (e : T.F ≃+* M.F)
    (v : T.F → ℝ) (w : M.F → ℝ) (he : ∀ f, w (e f) = v f)
    {f : T.F} (h : AlgebraicResidue A v f) :
    AlgebraicResidue (A.map e.toRingHom) w (e f) := by
  obtain ⟨P,hP,h⟩ := h
  let A' := A.map e.toRingHom
  let j : A →+* A' := (e.toRingHom.comp A.subtype).codRestrict A'
    (fun t => ⟨t,t.property,rfl⟩)
  have hj : Function.Injective j := fun t s hts => Subtype.ext (e.injective (congrArg Subtype.val hts))
  have hm : A'.subtype.comp j = e.toRingHom.comp A.subtype := rfl
  refine ⟨P.map j,fun h => hP (Polynomial.map_injective j hj (h.trans (Polynomial.map_zero j).symm)),?_⟩
  change (P.map j).eval₂ A'.subtype (e f) = 0 ∨ 0 < w ((P.map j).eval₂ A'.subtype (e f))
  have hev : P.eval₂ (e.toRingHom.comp A.subtype) (e f) = e (P.eval₂ A.subtype f) :=
    (Polynomial.hom_eval₂ P A.subtype e.toRingHom f).symm
  rw [Polynomial.eval₂_map,hm,hev]
  rcases h with h | h
  · exact .inl (by rw [h,map_zero])
  exact .inr (h.trans_eq (he _).symm)

set_option maxHeartbeats 1600000 in
theorem exclude (hp : p.Prime) (F : ResidualFacts T)
    {l : ℕ} (hden : DenominatorInput.{u} p l) (hstrict : StrictInput T p l)
    (R : WideTower Z) (href : Marking.Refined R (SystemSet.{u} p l))
    (hfull : R.Complete) {live : Chart T → Prop}
    (hP : ∀ i, live (R.P i)) (hR : Marking.Restartable R live)
    (A₀ : Subring T.F) (hA₀ : (A₀ : Set T.F) ⊆ Z.A)
    (htriv : ∀ Y, live Y → TrivialOn A₀ Y.v)
    (hres : ∀ Y, live Y → ∀ v, Y.AtPoint v → ∀ f ∈ Y.A, AlgebraicResidue A₀ v f) :
    False := by
  obtain ⟨v,hu,hq,hC,hi,hf,hAt⟩ := F.cluster R
  have hrec := R.recorded hfull (F.weight hq) hu
    (fun i => F.weight (Chart.normalized (F.fixed (R.P i)))) hq hf
  have hprime := R.divisorial_cluster hp F.fixed href hden hstrict F.equality
    (F.weight hq) hq hu hC hi hf hAt hrec
  obtain ⟨X,b,J,L,Θ,H,n,G,hx,hj,hL,hpush,hpull,hv,hb,hiso,hforce,
      hc,_,hz,hspan,hrows⟩ :=
    R.profile_data hp hprime hq hC hi hf hAt hrec
  have hprefix : Nonempty (Prefix R b J Θ H) := by
    refine ⟨⟨⟨L,hx,hL,hpush,hpull⟩,hj,n,v,hq,hf,hv,hb,hc,hiso,?_⟩⟩
    intro i
    obtain ⟨j,hle,g,hg,he⟩ := hrows i
    exact ⟨j,hle,g,(hspan _ hg).2,fun e => hz (e ▸ hg),he⟩
  obtain ⟨A⟩ := hprefix

  let Y := R.Y 0
  let a := Resolution.compose Y.a b
  let e := Y.ι.trans b.pull
  let base := A₀.map e.toRingHom
  have hbase : ∀ f ∈ base, ∀ P : Prime Y.W, 0 ≤ ord P (a.pull.symm f) := by
    rintro _ ⟨f,hf,rfl⟩ P
    have ha := R.start.rings.1 (hA₀ hf)
    change 0 ≤ ord P (Y.a.pull.symm (b.pull.symm (b.pull (Y.ι f))))
    rw [b.pull.symm_apply_apply]
    rcases ha with h|h
    · change Y.a.pull.symm (Y.ι f) = 0 at h
      rw [h,ord,Scheme.ord_zero]
      exact le_rfl
    · simpa using h P trivial
  have hval : TrivialOn base (primeWeight J Θ) := by
    rintro _ ⟨f,hf,rfl⟩
    change primeWeight J Θ (b.pull ((R.Y 0).ι f)) = 0
    rw [hv]
    apply (isClosed_eq (continuous_apply f) (continuous_const (y := (0:ℝ)))).mem_of_mapClusterPt hu
    exact Eventually.of_forall fun i => by
      change (R.P i).v f / (R.P i).q = 0
      rw [htriv _ (hP i) f hf,zero_div]
  have halg : ∀ f ∈ Complement a Y.D, AlgebraicResidue base (primeWeight J Θ) f := by
    intro f hf
    obtain ⟨g,rfl⟩ := e.surjective f
    have hg : g ∈ Y.C := by
      change b.pull (Y.ι g) = 0 ∨ ∀ P : Prime Y.W, P ≠ Y.D →
        0 ≤ ord P (Y.a.pull.symm (b.pull.symm (b.pull (Y.ι g)))) at hf
      change Y.ι g = 0 ∨ ∀ P : Prime Y.W, P ≠ Y.D → 0 ≤ ord P (Y.a.pull.symm (Y.ι g))
      simpa using hf
    obtain ⟨i,hi⟩ := R.cofinal g hg
    exact map_residue A₀ e v _ hv (hres _ (hP i) _ (hAt i) g ((R.selected i).1.1 hi))
  have samp (D : WideTower Z) (i : ℕ) (hl : live (D.P i)) (w : X.F → ℝ)
      (hw : ∀ f, w (b.pull ((R.Y 0).ι f)) = D.orderAt i f) : TrivialOn base w := by
    rintro _ ⟨f,hf,rfl⟩
    change w (b.pull ((R.Y 0).ι f)) = 0
    rw [hw,orderAt,htriv _ hl _ hf,zero_div]
  obtain ⟨B,hB,hS⟩ := A.samples hp F.sampleFacts hR (TrivialOn base) samp
    (F.smooth A.model.canonical hx hj) (F.dilute hx J hj) F.perturb
  have := Y.affine
  have hW := Y.data.2.2.2.2.2.2.1.2.1
  have hspan := Wide.complement_span a hW Y.D
  obtain ⟨D,_,_,hD,hs⟩ := diagonalSequenceWith (TrivialOn base) H hspan B hB hS
  apply excludeGenericResidualSequence hp hx hW Y.affine a Y.D J hj Θ base hbase D hval hs halg
  intro w q l h _ hsc hq hrows
  apply hforce w q l h hsc hq
  intro i
  have hi : H.P i ∈ Set.range D.rows := hD.symm ▸ Set.mem_range_self i
  obtain ⟨j,hj⟩ := hi
  rw [← hj]
  exact hrows j

end WideTower
end BCHM.Graphs.Generic
end
