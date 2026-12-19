module

public import BCHM.FixedParts
public import BCHM.Session5.DesGenerator
public import BCHM.Session5.DesModels
import Mathlib.Tactic.Abel

/-! Composition of actual pullbacks and the equality behind subtraction
of the fixed part on every dominating comparison model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {W V Y U : Variety k}
variable {f : W.S ⟶ V.S} {g : Y.S ⟶ W.S}

lemma composeProper (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hv : IsNormal V.S) (hw : IsNormal W.S)
    {D : Divisor V} {E : Divisor W} {F : Divisor Y}
    (h : ProperRestriction f D E) (h' : ProperRestriction g E F) :
    ProperRestriction (g ≫ f) D F := by
  have hcopy := h
  obtain ⟨n,c,A,ha,rfl,_⟩ := hcopy
  choose B hb hB using fun i => properCartierExists hf hv (ha i)
  have he := properUnique hf hv h (properSum hB c Finset.univ)
  rw [he] at h'
  choose C hc hC using fun i => properCartierExists hg hw (hb i)
  rw [properUnique hg hw h' (properSum hC c Finset.univ)]
  refine properSum ?_ c Finset.univ
  intro i
  obtain ⟨φ,hφ,hφ'⟩ := surjectiveFieldMap hf
  obtain ⟨ψ,hψ,hψ'⟩ := surjectiveFieldMap hg
  obtain ⟨θ,hθ,hθ'⟩ := surjectiveFieldMap (f := g ≫ f) (hf.comp hg)
  refine ⟨1,fun _ => 1,fun _ => A i,fun _ => ha i,by simp,?_⟩
  intro P
  obtain ⟨a,h⟩ := Session1.frames_of_cartier (ha i) (f (g P.val))
  have h₁ := properFrame hf hv (hB i) φ hφ (x := g P.val) h
  obtain ⟨O,hO,hn,h₂⟩ := properFrame hg hw (hC i) ψ hψ (x := P.val) h₁
  refine ⟨fun _ => a,fun _ => ψ (φ a),fun _ => ⟨h,(hθ _ _).mpr ?_,hn⟩,
    by simpa using h₂ P hO⟩
  obtain ⟨z,hz,_⟩ := (hθ a (θ a)).mpr rfl
  rw [← hz,hθ',Scheme.Hom.stalkMap_comp]
  exact ((congrArg ψ (hφ' _ z)).trans (hψ' _ _)).symm

lemma partsRelation (hf : ProjectiveOver f) (hs : Function.Surjective f)
    (hv : IsNormal V.S) (hw : IsNormal W.S) {B G : Divisor V} {A L M E T : Divisor W}
    (t : ℝ) (D : Parts (B + t • G)) (hl : ProperRestriction f B L)
    (hm : ProperRestriction f G M) (a : Modification Y W) (g : Y.S ⟶ D.Y.S)
    (hc : g ≫ D.a.f = a.f ≫ f) {Q F A' R N : Divisor Y}
    (hQ : ProperRestriction g D.Q Q) (hF : ProperRestriction g D.F F)
    (hA : ProperRestriction a.f A A')
    (hR : ProperRestriction a.f (L + t • A - T - E) R)
    (hN : ProperRestriction a.f (E + T + t • M) N) :
    Q + F + t • A' = N + R := by
  have hsum := properAdd hN hR
  rw [show E + T + t • M + (L + t • A - T - E) = L + t • M + t • A by abel] at hsum
  have hr := properSub hsum (show ProperRestriction a.f (t • A) (t • A') from by
    simpa only [zero_add] using properLinear
      (show ProperRestriction a.f 0 0 from by simpa using properSub hA hA) hA t)
  rw [add_sub_cancel_right] at hr
  have hh := composeProper hs (Resolution.surjective a) hv hw (properLinear hl hm t) hr
  have hg := surjectiveLift D.a g a f hf hs hc
  have hd : RCartier (B + t • G) := by
    obtain ⟨n,c,S,hS,he,_⟩ := properLinear hl hm t
    exact ⟨n,c,S,hS,he⟩
  have hx := composeProper (Resolution.surjective D.a) hg hv D.normal
    (pullProper D.a hv D.normal hd D.total) (properAdd hQ hF)
  rw [hc] at hx
  exact eq_sub_iff_add_eq.mp (properUnique (f := a.f ≫ f)
    (hs.comp (Resolution.surjective a)) hv hx hh)

/-- Over any field the fixed-part comparison is equivalent to the eventual
ampleness of the remainders. This isolates the precise condition that the
coordinate convergence argument must supply. -/
theorem comparePartsIffAmple (f : W.S ⟶ V.S) (ζ : V.S ⟶ U.S) (hu : IsAffine U.S)
    (hf : ProjectiveOver f) (hz : ProjectiveOver ζ) (hs : Function.Surjective f)
    (hw : Regular W) (hv : IsNormal V.S)
    (A E : Divisor W) (G : Divisor V) (ha : VeryAmple A)
    (hg : Cartier G) (hG : 0 ≤ G)
    (he : 0 ≤ E)
    (hi : ∃ d₀ : ℕ, IdealComparison f A G d₀)
    (T : ℕ → TraceSystem (f ≫ ζ))
    (t : ℕ → ℝ) (htp : ∀ i, 0 < t i)
    (htq : ∀ i, ∃ q : ℚ, t i = q) (D : ℕ → Divisor V) (hd : ∀ i, QCartier (D i)) :
    (∀ᶠ i in atTop, ∀ᶠ s in atTop, ∃ P : Parts (D i + t i • G),
      Compares f A E (D i) G (T s) (t i) P) ↔
    ∀ᶠ i in atTop, ∀ᶠ s in atTop, ∃ L, ProperRestriction f (D i) L ∧
      Ample (f ≫ ζ) (L + t i • A - (T s).T - E) := by
  constructor
  · intro h
    filter_upwards [h] with i hi
    filter_upwards [hi] with s hs
    obtain ⟨_,L,_,hL,_,ha,_⟩ := hs
    exact ⟨L,hL,ha⟩
  intro h
  obtain ⟨M,_,hm⟩ := properCartierExists hs hv hg
  filter_upwards [h] with i hiApprox
  filter_upwards [hiApprox] with s hsApprox
  obtain ⟨L',hl',hr⟩ := hsApprox
  obtain ⟨q,hq⟩ := htq i
  have hq' : 0 < q := by exact_mod_cast (htp i).trans_eq hq
  rw [hq] at hr ⊢
  obtain ⟨R,hR⟩ := fixedOnGraphOverField f ζ hu hf hz hs hw hv A E L' M (D i) G ha he
    (hd i) hg hG hl' hm hi (T s) q hq' hr
  refine ⟨R,L',M,hl',hm,hr,?_⟩
  intro Y a g hy hcomm P Q F A' R' N hP hQ hF hA hR' hN
  have hfixed := hR Y a g hy hcomm P F N hP hF hN
  have heq := partsRelation hf hs hv (normalOfRegular hw) (q : ℝ) R hl' hm
    (chainMod a (T s).a) g (hcomm.trans (Category.assoc _ _ _).symm) hQ hF hA hR' hN
  exact ⟨hfixed,subtractFixed _ _ _ _ _ _ _ hfixed heq⟩

-- @proof nv:prop:grob | 11594 | frontier
/-- For sufficiently late rational approximations and traces, the free
and fixed parts satisfy both graph inequalities, with relatively ample
remainder. The curve degrees used in the numerical coordinates are
unweighted, so we assume the ground field is algebraically closed. -/
theorem compareParts [IsAlgClosed k] (f : W.S ⟶ V.S) (ζ : V.S ⟶ U.S) (hu : IsAffine U.S)
    (hf : ProjectiveOver f) (hz : ProjectiveOver ζ) (hs : Function.Surjective f)
    (hw : Regular W) (hv : IsNormal V.S)
    (A E : Divisor W) (H G B : Divisor V) (ha : VeryAmple A) (hh : VeryAmple H)
    (hg : Cartier G ∧ 0 ≤ G ∧ ∃ c : ℕ, 0 < c ∧ LinEq G (c • H))
    (hb : RCartier B) (he : 0 ≤ E)
    (hi : ∃ d₀ : ℕ, IdealComparison f A G d₀)
    (T : ℕ → TraceSystem (f ≫ ζ)) (L : Divisor W) (hl : ProperRestriction f B L)
    (C : CartierCoordinates (f ≫ ζ))
    (hc : Tendsto (fun s => C.coord ((T s).T - (L-E))) atTop (𝓝 0))
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (htp : ∀ i, 0 < t i)
    (htq : ∀ i, ∃ q : ℚ, t i = q) (D : ℕ → Divisor V) (hd : Approximates t B D) :
    ∀ᶠ i in atTop, ∀ᶠ s in atTop, ∃ P : Parts (D i + t i • G),
      Compares f A E (D i) G (T s) (t i) P := by
  apply (comparePartsIffAmple f ζ hu hf hz hs hw hv A E G ha hg.1 hg.2.1 he hi T
    t htp htq D hd.1).mpr
  filter_upwards [ampleRemainder f ζ hf hz hs hw hv A E L B ha hl C
    (fun s => (T s).T) hc t ht htp D hd] with i hiApprox
  obtain ⟨L',hl',hamp⟩ := hiApprox
  filter_upwards [hamp] with s hr
  exact ⟨L',hl',hr⟩

alias comparePartsAlgClosed := compareParts

end BCHM.NV
end
