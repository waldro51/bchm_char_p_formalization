module

public import BCHM.Session4.AdjointPush
public import BCHM.Session4.ZeroCentre
public import BCHM.Session4.StageRestrict
public import BCHM.Session4.RealLength
public import BCHM.Session4.FibreDimensions
public import BCHM.Session5.Vertices
public import BCHM.Session5.MovMulti
public import BCHM.Session5.Principal
public import BCHM.Session5.Relative
public import BCHM.Session4.Centre
public import BCHM.Session4.ExRationalLC
import BCHM.Session4.ExSNC
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X Y U W : Variety k} {π : X.S ⟶ U.S}
  {K B : Divisor X} {L G F : Divisor Y} {α : CurveClass X} {β : CurveClass Y}
  {γ : CurveClass W}

/-- In the length proof a modification is only needed for pairs on a
source of the current dimension. -/
def LengthModification (k : Type u) [Field k] (p n : ℕ) : Prop :=
  ∀ {T : Variety k}, InRange p T → topologicalKrullDim T.S = n →
    ∀ K B : Divisor T, SubPair K B → IsBoundary B → RationalDiv B → QCartier (K+B) →
      QFactorial T ∨ LC K B →
    ∃ (Y : Variety k) (a : Modification Y T) (L G F : Divisor Y),
      QFactorial Y ∧ Dlt L G ∧ PushesTo a L K ∧ PushesTo a G B ∧
      (∀ E, Exceptional a E → G E = 1) ∧ PullsTo a (K+B) (L+G+F) ∧
      0 ≤ F ∧ a.f '' support F ⊆ NonLocus K B ∧ (LC K B → F = 0)

private theorem normalizePrime (E : Prime Y) :
    ∃ N : PrimeNormalization E, ProjectiveOver N.ν ∧ Set.range N.ν = E.locus ∧
      topologicalKrullDim Y.S = topologicalKrullDim N.T.S + 1 := by
  obtain ⟨R,i,hi,hc,he⟩ := NV.pointClosure E.val
  obtain ⟨T,n,hn,hf⟩ := Resolution.normalization R
  let N : PrimeNormalization E := ⟨R,T,i,hc,hi.2,he,n,hf,hn⟩
  have hh : ProjectiveOver N.ν :=
    ⟨IsProjectiveMorphism.comp n.projective.1 hi.1,
      by rw [PrimeNormalization.ν,Category.assoc,hi.2,n.projective.2]⟩
  refine ⟨N,hh,?_,?_⟩
  · change Set.range (n.f ≫ i) = E.locus
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
      (Resolution.surjective n),Set.image_univ]
    exact he
  · have hdim : topologicalKrullDim R.S = topologicalKrullDim (closure {E.val}) :=
      (i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq
    change topologicalKrullDim Y.S = topologicalKrullDim T.S + 1
    rw [dimensionOfModification n,hdim,dimensionAt Y E.val,E.property,WithBot.coe_one]

variable [IsAlgClosed k]

/-- An adjoint ray on a normalization lying over the test ray cannot
have negative degree on the restriction of the non-lc error. Otherwise
a component of its support would carry the test ray downstairs. -/
private theorem errorSign {a : Modification Y X} {g : W.S ⟶ Y.S}
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hw : IsNormal W.S) (hg : ProjectiveOver g)
    (hp : ProjectiveOver ((g ≫ a.f) ≫ π)) (hα : α ∈ Cone π)
    (hγ : Extremal ((g ≫ a.f) ≫ π) γ) (hq : PushesClass (g ≫ a.f) γ α)
    (hb : PushesClass g γ β) (hf : QCartier F) (he : 0 ≤ F)
    (hη : g (genericPoint W.S) ∉ support F)
    (havoid : ∀ Z, IsClosed Z → IsIrreducible Z → Z ⊆ a.f '' support F → α ∉ ConeOn π Z) :
    0 ≤ β F := by
  obtain ⟨m,hm,hM⟩ := hf
  have hs : support (m • F) ⊆ support F := by
    rintro x hx
    obtain ⟨Q,hQ,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr (fun hz =>
      Finsupp.mem_support_iff.mp hQ (by rw [Finsupp.smul_apply,hz,smul_zero])),hx⟩
  obtain ⟨D,hr,hD,hS⟩ := BPF.restrictEffectiveCartier hw hy hM
    (nsmul_nonneg he m) (fun h => hη (hs h))
  have hres : Restricts g F ((m : ℝ)⁻¹ • D) := by
    refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => m • F,fun _ => D,fun _ => hr,?_,by simp⟩
    simp only [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀
      (show (m : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hm.ne')]
  by_contra! hn
  have hr' := realCartier hr.2.1
  have hneg := (hb _ _ hres).trans_lt hn
  rw [coneSmul hw hr' _ hγ.1] at hneg
  have hd : γ D < 0 := lt_of_not_ge fun hn => hneg.not_ge (mul_nonneg (by positivity) hn)
  obtain ⟨P,hP,hc⟩ := negativeSupport hw _ hp γ hγ D hr' hD hd
  have hproj : ProjectiveOver (g ≫ a.f) :=
    ⟨IsProjectiveMorphism.comp hg.1 a.projective.1,by rw [Category.assoc,a.projective.2,hg.2]⟩
  have := isProper_of_isProjectiveMorphism _ hproj.1
  refine havoid ((g ≫ a.f) '' P.locus) ((g ≫ a.f).isClosedMap _ isClosed_closure)
    (isIrreducible_singleton.closure.image _ (g ≫ a.f).continuous.continuousOn)
    ?_ (pushOn hx hw hproj hc hα hq)
  rintro _ ⟨x,hx,rfl⟩
  have hx' : x ∈ support D := Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hP.ne',hx⟩
  rw [hS] at hx'
  exact ⟨_,hs hx',rfl⟩

private theorem adjointClass {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p Y)
    {ρ : Y.S ⟶ U.S} (hp' : ProjectiveOver ρ) (hy : QFactorial Y) (h : Dlt L G)
    (E : Prime Y) (he : G E = 1) (N : PrimeNormalization E)
    {γ : CurveClass N.T} (hβ : β ∈ Cone ρ) (hpush : PushesClass N.ν γ β) :
    ∃ M D, LC M D ∧ γ (M+D) = β (L+G) := by
  let B := G-E.divisor
  have heq : E.divisor+B = G := by simp [B]
  have hb : B E = 0 := by simp [B,Prime.divisor,he]
  obtain ⟨M,D,⟨_,L',⟨t,ht⟩,_,hres⟩,hlc⟩ :=
    lcAdjunction hp hr L B (by rw [heq]; exact h.1) hb N
  have hn := h.1.2.1.1
  have hlin : RelLinEq ρ (L'+E.divisor+B) (L+G) :=
    (RelLinEq.ofTwist (Session5.principalTwist ht ρ)).congrDiff (by rw [← heq]; abel)
  have hnum := numericalOfLinear ρ hp' hn _ _ hlin
  refine ⟨M,D,hlc,(hpush _ _ (restrictProper hn hres)).trans ?_⟩
  have h1 := realCartierOfFactorial hy (L'+E.divisor+B)
  have h2 := h.1.2.1.2.2
  exact cone_eq h1 h2 (fun C hv => degree_eq hn h1 h2 hnum hv) hβ

/-- Only the lc length bound in strictly smaller dimension is used. -/
theorem primeStepWith {p n : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (modify : LengthModification k p n)
    (ih : ∀ {T : Variety k} {v : T.S ⟶ U.S} {m : ℕ}, m < n → InRange p T →
      ProjectiveOver v → topologicalKrullDim T.S = m → ∀ A D : Divisor T, LC A D →
      ∀ γ : CurveClass T, Extremal v γ → γ (A+D) < 0 → RationalGenerator v (A+D) m γ)
    (hπ : ProjectiveOver π) (hd : topologicalKrullDim X.S = n) (h : LC K B)
    (hq : QFactorial X) (hb : RationalDiv B) (hα : Extremal π α) (hn : α (K+B) < 0)
    (P : Prime X) (hs : α P.divisor < 0) : RationalGenerator π (K+B) (n-1) α := by
  have hx := h.2.1.1
  obtain ⟨c,v,hc,hc',hdv,hcarry,havoid⟩ := findCentre hp hπ h hq hb hα P hs
  let Δ := B + (c : ℝ) • P.divisor
  have hΔ : SubPair K Δ := ⟨hx,h.2.1.2.1,realCartierOfFactorial hq _⟩
  have hb' : IsBoundary Δ := by
    refine ⟨add_nonneg h.1 (smul_nonneg (by exact_mod_cast hc) (Comparison.primeEffective P)),?_⟩
    intro Q
    by_cases hP : P = Q
    · subst Q
      simp only [Δ,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Prime.divisor,
        Finsupp.single_eq_same,mul_one]
      linarith
    simpa [Δ,Prime.divisor,hP] using h.2.bound Q
  have hrat : RationalDiv Δ := by
    intro Q
    obtain ⟨r,hr⟩ := hb Q
    by_cases hP : P = Q
    · subst Q
      exact ⟨r+c,by simp [Δ,Prime.divisor,hr]⟩
    exact ⟨r,by simp [Δ,Prime.divisor,hP,hr]⟩
  have hq' := rationalCartierOfReal hΔ.2.2 (rationalAdjoint hΔ.2.1 hrat)
  have hout : v.center ∉ NonLocus K Δ := by
    intro hm
    obtain ⟨v',d,hl,hn',hz⟩ := hm
    exact havoid _ isClosed_closure isIrreducible_singleton.closure
      (fun x hx => ⟨v',d,hl,hn',closure_minimal (Set.singleton_subset_iff.mpr hz)
        isClosed_closure hx⟩) hcarry
  obtain ⟨Y,a,L,G,F,hfac,hy,hl,hg,hfloor,hpull,he,hF,_⟩ :=
    modify hr hd K Δ hΔ hb' hrat hq' (.inl hq)
  obtain ⟨E,hE,hcent⟩ := liftCentre hp hΔ v hdv hout hy hl hpull hF
  obtain ⟨N,hN,himage,hnd⟩ := normalizePrime E
  let g := N.ν ≫ a.f
  have hgp : ProjectiveOver g :=
    ⟨IsProjectiveMorphism.comp hN.1 a.projective.1,by rw [Category.assoc,a.projective.2,hN.2]⟩
  have hρ : ProjectiveOver (a.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hπ.1,by rw [Category.assoc,hπ.2,a.projective.2]⟩
  have hgp' : ProjectiveOver (g ≫ π) :=
    ⟨IsProjectiveMorphism.comp hgp.1 hπ.1,by rw [Category.assoc,hπ.2,hgp.2]⟩
  have hν : Set.range g = a.f '' E.locus := by
    change Set.range (⇑a.f ∘ ⇑N.ν) = _
    rw [Set.range_comp,himage]
  have := isProper_of_isProjectiveMorphism _ hgp.1
  have hmem : v.center ∈ Set.range g := hν.symm ▸ hcent
  obtain ⟨γ,hγ,hpush⟩ := liftRay hx N.normal π hπ g hgp α hα
    (cone_on_mono (closure_minimal (Set.singleton_subset_iff.mpr hmem) g.isClosedMap.isClosed_range) hcarry)
  have hY := hy.1.2.1.1
  obtain ⟨β,hβ,hγβ⟩ := push_exists (π := a.f ≫ π) hY N.normal hN
    (by rw [← Category.assoc]; exact hγ.1 : γ ∈ Cone (N.ν ≫ a.f ≫ π))
  have hβα := pushThrough hx (show PushesClass (N.ν ≫ a.f) γ α from hpush) hγβ
  have hqF : QCartier F := by
    have h1 := Session5.ratOfQC (qPullback hx hY a hq' hpull)
    have h2 := rationalAdjoint hy.1.2.1.2.1 (rationalUpstairs hg hrat hfloor)
    apply Session5.qcOfRat hfac
    intro Q
    obtain ⟨r,hr⟩ := h1 Q
    obtain ⟨s,hs⟩ := h2 Q
    refine ⟨r-s,?_⟩
    rw [Finsupp.add_apply,hs] at hr
    rw [Rat.cast_sub]
    linarith
  have hη : N.ν (genericPoint N.T.S) ∉ support F := by
    intro hm
    obtain ⟨z,hz⟩ := hmem
    have hz' : N.ν z ∈ support F :=
      ((genericPoint_specializes z).map N.ν.continuous).mem_closed (supportClosed F) hm
    exact hout (hF ⟨_,hz',hz⟩)
  have hsign := errorSign hx hY N.normal hN hgp' hα.1 hγ hpush hγβ hqF he hη
    (fun Z hz hzi hs => havoid Z hz hzi (hs.trans hF))
  have hrY : InRange p Y := ⟨hr.1,(dimensionOfModification a).trans_lt hr.2⟩
  obtain ⟨M,D,hlc,hadj⟩ := adjointClass hp hrY hρ hfac hy E hE N hβ hγβ
  have hle : γ (M+D) ≤ α (K+B) := by
    have hsum : β (L+G+F) = β (L+G) + β F := by
      simpa only [one_smul,one_mul] using
        cone_linear hY hy.1.2.1.2.2 (realCartierOfFactorial hfac F) 1 hβ
    have hres := hβα _ _ (restrictPull hx hY hΔ.2.2 hpull)
    have ht : α (K+Δ) ≤ α (K+B) := by
      rw [show K+Δ = K+B+(c : ℝ) • P.divisor by simp [Δ,add_assoc],
        cone_linear hx h.2.1.2.2 (realCartierOfFactorial hq _) _ hα.1]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hc) hs.le)
    rw [hadj]
    exact (le_add_of_nonneg_right hsign).trans (hsum.symm.trans_le (hres.trans_le ht))
  obtain ⟨m,hm⟩ := dimensionNatural N.T
  have heq : n = m+1 := by
    have hdim : (n : WithBot ℕ∞) = (m : WithBot ℕ∞) + 1 :=
      hd.symm.trans ((dimensionOfModification a).symm.trans (hnd.trans (by rw [hm])))
    exact_mod_cast hdim
  have hmn : m < n := by omega
  have hrN : InRange p N.T := ⟨hr.1,by
    rw [hm]; exact (show (m : WithBot ℕ∞) < n by exact_mod_cast hmn).trans (hd.symm.trans_lt hr.2)⟩
  have hgen := ih hmn hrN hgp' hm M D hlc γ hγ (hle.trans_lt hn)
  rw [show n-1 = m by omega]
  exact pushLength hx N.normal hgp h.2.1.2.2 hlc.2.1.2.2 hα.1 hpush hn hle hgen

end BCHM.Session4
end
end
