module

public import BCHM.Graphs
public import BCHM.Session3.ZeroCase

import all BCHM.Session3.ZeroCase
import BCHM.Session3.ExtraBase

/-! Reduction to two components. In the open restrictions the total
dimension does not change, so the same upper bound p + 1 works on
every chart. All fields still have characteristic p. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session3.Zero
open Graphs Comparison Glue
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W T U : Variety k}
    {p : ℕ} [CharP k p]
private theorem avoid_intersection_through_char (hp : p.Prime) (hd : InRange (p+1) X)
    (a : Modification X W) (hf : QFactorial X) (ha : Small a)
    (hc : Contraction a.f) (hr : RankOne a.f) (K B : Divisor X) (h : Dlt K B)
    (hn : Ample a.f (-(K+B))) (hq : RationalDiv B)
    (S P : Prime X) (hs : B S = 1) (hs' : Ample a.f (-S.divisor))
    (hb : B P = 1) (hne : S ≠ P) {ρ : ℚ}
    (hz : NumEq a.f (P.divisor + (ρ:ℝ) • S.divisor) 0)
    (x : W.S) (hx : FailsAt a K B x) (hxP : x ∈ a.f '' P.locus ∨ Ample a.f P.divisor)
    (O : W.S.Opens) (ho : x ∈ O) (hgood : ρ = 0 → ∀ y ∈ O, FailsAt a K B y → y ∈ a.f '' P.locus)
    (hdesc : ∀ D : Divisor X, QCartier D → NumEq a.f D 0 → Descends a.f D)
    (htwo : ∀ (Y T : Variety k), topologicalKrullDim Y.S = topologicalKrullDim X.S →
      InRange (p+1) Y → 3 ≤ topologicalKrullDim Y.S →
      ∀ d : TwoFloors Y T, RankOne d.f.f → d.ρ = ρ → (d.ρ = 0 → OffSecond d) → HasFlip d) :
    False := by
  have hX := h.1.2.1.1
  have hw := hc.2.1
  obtain ⟨C,hv,hneg,hzero⟩ := negative_test a hX hf hr
  have h3 := dim_three a hX hw ha C hv
  have hS := hneg _ hs'
  have hD := hneg _ hn
  have hK := Session5.ratOfCanonical h.1.2.1.2.1
  have hr₁ := Session5.ratAdd hK hq
  obtain ⟨m,hm,hM⟩ := Session5.qcOfRat hf hr₁
  obtain ⟨D,hiD,hpD⟩ := Resolution.push_integral a hw _ hM
  obtain ⟨G,hg,hG,hgs,hgp,hlt,hl,hu,hda⟩ := lower K B h hf hq C hD S P hne hs hb
  have hr₂ := Session5.ratAdd hK
    (Session5.ratAdd (Session5.ratAdd (rat_prime S) (rat_prime P)) hg)
  obtain ⟨q,hq,hqc,hqz⟩ := slope a hX hf C hzero S hS _ hr₁ hD
  obtain ⟨r,hr',hrc,hrz⟩ := slope a hX hf C hzero S hS _ hr₂ hda
  obtain ⟨L,hL,hP⟩ := principal_open x (hdesc _ (Session5.qcOfRat hf
    (Session5.ratAdd (rat_prime P) (rat_scale (rat_prime S) ρ))) hz)
  obtain ⟨M,hM,hq'⟩ := principal_open x (hdesc _ hqc hqz)
  obtain ⟨N,hN,hr''⟩ := principal_open x (hdesc _ hrc hrz)
  obtain ⟨V,hV,hxV,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ O ⊓ L ⊓ M ⊓ N from ⟨⟨⟨ho,hL⟩,hM⟩,hN⟩)
  obtain ⟨z,hzx⟩ := Resolution.surjective a x
  let R := a.f ⁻¹ᵁ V
  have hzR : z ∈ R := show a.f z ∈ V by rwa [hzx]
  have hR : (R : Set X.S).Nonempty := ⟨z,hzR⟩
  let Y := Open.openPart X R hR
  let T := Open.openPart W V ⟨x,hxV⟩
  let t : T.S := ⟨x,hxV⟩
  let i : Y.S ⟶ X.S := R.ι
  let j : T.S ⟶ W.S := V.ι
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion R.ι)
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion V.ι)
  have hy : IsNormal Y.S := Open.normalOpenPart X hX R
  obtain ⟨b,hb⟩ := Open.openModel a V ⟨x,hxV⟩ hR
  have hc' : Contraction b.f := hb.symm ▸ Open.contractionOpen hc V ⟨x,hxV⟩ hR
  have he : i ≫ a.f = b.f ≫ j := by rw [hb]; exact (morphismRestrict_ι a.f V).symm
  have him : Set.range i = a.f ⁻¹' Set.range j := by
    change Set.range R.ι = a.f ⁻¹' Set.range V.ι
    rw [R.range_ι,V.range_ι]; rfl
  have ha' := small a b i j he ha
  have hf' := Open.factorial i hf
  have hn' : ¬ Ample b.f (Open.divisor i K + Open.divisor i B) := by
    intro hpos
    apply hx j.opensRange (show x ∈ j.opensRange from ⟨t,rfl⟩)
    exact ⟨Y,T,i,j,b,_,_,inferInstance,inferInstance,rfl,rfl,he,him,rfl,
      (Open.proper i).mpr ⟨realCartierOfFactorial hf K,fun _ => rfl⟩,
      (Open.proper i).mpr ⟨realCartierOfFactorial hf B,fun _ => rfl⟩,
      Open.flip_self b hy hf' ha' hc' _ _ hpos⟩
  have hnon := (Open.nontrivial b hy hf' (Open.ample i j he him hs') hn').1
  have hsR : S ∈ Set.range (Open.prime i) := by
    by_contra hn
    apply hnon
    ext Q
    simp [Prime.divisor,show S ≠ Open.prime i Q from fun e => hn ⟨Q,e.symm⟩]
  have hpR : P ∈ Set.range (Open.prime i) := by
    rcases hxP with hxP|hA
    · obtain ⟨w,hw,hwx⟩ := hxP
      have hwR : w ∈ R := show a.f w ∈ V by rwa [hwx]
      exact Open.prime_of_image i P ⟨⟨P.val,
        (specializes_iff_mem_closure.mpr hw).mem_open R.isOpen hwR⟩,rfl⟩
    · by_contra hnot
      apply (Open.nontrivial b hy hf' (Open.ample i j he him hA) hn').1
      ext Q
      simp [Prime.divisor,show P ≠ Open.prime i Q from fun e => hnot ⟨Q,e.symm⟩]
  obtain ⟨A,rfl⟩ := hpR
  obtain ⟨S',rfl⟩ := hsR
  have hdim : topologicalKrullDim Y.S = topologicalKrullDim X.S :=
    ExtraBase.dimension X R hR
  have him' : Set.range i ⊆ a.f ⁻¹' (↑(O ⊓ L ⊓ M ⊓ N) : Set W.S) := by
    rintro _ ⟨y,rfl⟩
    exact hsub y.property
  refine solve_open a b i j rfl rfl he him hy hc' hV hf hw ha hr K B G h S' A
    (fun h => hne (congrArg _ h)) hs' hg hG hgs hgp hlt hl hu hq hr'
    (ρ := ρ) (hP Y i fun _ hx => (him' hx).1.1.2)
    (hq' Y i fun _ hx => (him' hx).1.2)
    (hr'' Y i fun _ hx => (him' hx).2)
    hm hiD hpD t hx ?_ (htwo Y T hdim ⟨hd.1,hdim.trans_lt hd.2⟩ (h3.trans_eq hdim.symm))
  exact fun hρ y hy' => hgood hρ (j y) (hsub y.property).1.1.1 hy'

theorem opposite_dimension_through_char (hp : p.Prime) (hd : InRange (p+1) X)
    (a : Modification X W) (hf : QFactorial X) (ha : Small a)
    (hc : Contraction a.f) (hr : RankOne a.f) (K B : Divisor X) (h : Dlt K B)
    (hn : Ample a.f (-(K+B))) (hq : RationalDiv B)
    (S P : Prime X) (hs : B S = 1) (hs' : Ample a.f (-S.divisor))
    (hb : B P = 1) (ha' : Ample a.f P.divisor)
    (hdesc : ∀ D : Divisor X, QCartier D → NumEq a.f D 0 → Descends a.f D)
    (htwo : ∀ (Y T : Variety k), topologicalKrullDim Y.S = topologicalKrullDim X.S →
      InRange (p+1) Y → 3 ≤ topologicalKrullDim Y.S →
      ∀ d : TwoFloors Y T, RankOne d.f.f → 0 < d.ρ → HasFlip d) :
    FlipExists a K B := by
  have hx := h.1.2.1.1
  have hw := hc.2.1
  obtain ⟨C,hv,hneg,hzero⟩ := negative_test a hx hf hr
  have hS := hneg _ hs'
  have hP := hneg (-P.divisor) (by simpa using ha')
  rw [Session4.degreeNeg hx C (realCartierOfFactorial hf P.divisor),neg_lt_zero] at hP
  have hne : S ≠ P := by rintro rfl; exact hS.not_ge hP.le
  obtain ⟨s,hds⟩ := Session5.ratDegree hx hf (rat_prime S) C
  obtain ⟨t,hdt⟩ := Session5.ratDegree hx hf (rat_prime P) C
  let ρ := (-t) / s
  have hρ : 0 < ρ := div_pos_of_neg_of_neg
    (neg_neg_of_pos (by exact_mod_cast (show (0 : ℝ) < t by rwa [← hdt])))
    (by exact_mod_cast (show (s : ℝ) < 0 by rwa [← hds]))
  have hz : NumEq a.f (P.divisor + (ρ:ℝ) • S.divisor) 0 := by
    apply hzero
    rw [linearDegree hx C _ _ _ (realCartierOfFactorial hf _) (realCartierOfFactorial hf _)]
    unfold ρ
    rw [Rat.cast_div,Rat.cast_neg,← hdt,← hds,div_mul_cancel₀ _ hS.ne,add_neg_cancel]
  have hall (x : W.S) : ¬ FailsAt a K B x := by
    intro hfail
    exact avoid_intersection_through_char hp hd a hf ha hc hr K B h hn hq S P hs hs' hb hne
      hz x hfail (.inr ha') ⊤ trivial (fun e => (hρ.ne' e).elim) hdesc
      (fun Y T heq hd h3 d hr he _ => htwo Y T heq hd h3 d hr (he.symm ▸ hρ))
  obtain ⟨m,hm,hM⟩ := Session5.qcOfRat hf (Session5.ratAdd
    (Session5.ratOfCanonical h.1.2.1.2.1) hq)
  obtain ⟨D,hD,hpD⟩ := Resolution.push_integral a hw _ hM
  have hl := local_of_flips a hx hw hm hpD (U := W) (𝟙 W.S) (Category.id_comp _) hall
  have he : Open.divisor (Y := W) (𝟙 W.S) D = D := by ext P; exact congrArg D (Subtype.ext rfl)
  rw [he] at hl
  have hmodel := global_model hw hD hl
  refine flip_of_model a hx hw ?_ (scaleModel hmodel (inv_pos.mpr (Nat.cast_pos.mpr hm)))
  intro Q E hE
  rw [Finsupp.smul_apply,smul_eq_mul,← hpD Q E hE,Finsupp.nsmul_apply,nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

theorem avoid_dimension_through_char (hp : p.Prime) (hd : InRange (p+1) X)
    (a : Modification X W) (hf : QFactorial X) (ha : Small a)
    (hc : Contraction a.f) (hr : RankOne a.f) (K B : Divisor X) (h : Dlt K B)
    (hn : Ample a.f (-(K+B))) (hq : RationalDiv B)
    (S P : Prime X) (hs : B S = 1) (hs' : Ample a.f (-S.divisor))
    (hb : B P = 1) (hz : NumEq a.f P.divisor 0)
    (x : W.S) (hx : FailsAt a K B x) (hxP : x ∈ a.f '' P.locus)
    (O : W.S.Opens) (ho : x ∈ O) (hgood : ∀ y ∈ O, FailsAt a K B y → x ⤳ y)
    (hdesc : ∀ D : Divisor X, QCartier D → NumEq a.f D 0 → Descends a.f D)
    (htwo : ∀ (Y T : Variety k), topologicalKrullDim Y.S = topologicalKrullDim X.S →
      InRange (p+1) Y → 3 ≤ topologicalKrullDim Y.S →
      ∀ d : TwoFloors Y T, RankOne d.f.f → d.ρ = 0 → OffSecond d → HasFlip d) :
    False := by
  obtain ⟨C,hv,hneg,_⟩ := negative_test a h.1.2.1.1 hf hr
  have hne : S ≠ P := by
    rintro rfl
    exact (hneg _ hs').ne (by simpa using hz.2 C hv)
  refine avoid_intersection_through_char hp hd a hf ha hc hr K B h hn hq S P hs hs' hb hne (ρ := 0)
    (by simpa using hz) x hx (.inl hxP) O ho ?_ hdesc
    (fun Y T heq hd h3 d hr e h => htwo Y T heq hd h3 d hr e (h e))
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  exact fun _ y hy hfy => (hgood y hy hfy).mem_closed (a.f.isClosedMap _ isClosed_closure) hxP

end BCHM.Session3.Zero
end
