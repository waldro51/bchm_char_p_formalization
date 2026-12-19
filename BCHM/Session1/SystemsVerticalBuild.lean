module

public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsVerticalBase
import BCHM.Session1.SystemsOpenRows
import BCHM.Session3.OpenModel
import BCHM.Session3.FlipOpen
import BCHM.Session3.FlipPositivity
import BCHM.Session4.OpenMargin
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! Putting the restrictions of the base and the vertical program
together. Both squares used in the two shrinkings are pullbacks. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Vertical
open Marked Session3.Open
variable {k : Type u} [Field k] [IsAlgClosed k] {U X V Y : Variety k}
    {π : X.S ⟶ U.S} {K C : Divisor X} {p : ℕ} [CharP k p]
    {D : Prime U} {D' : Prime V}

private theorem descend {i : Y.S ⟶ X.S} {r : V.S ⟶ U.S} {q : Y.S ⟶ V.S}
    [IsOpenImmersion i] [IsOpenImmersion r] (hi : i ≫ X.toSpec = Y.toSpec)
    (hr : r ≫ U.toSpec = V.toSpec) (hs : IsPullback i q π r)
    (h : SingleVertical q (divisor i C)) : SingleVertical π C := by
  obtain ⟨V',Y',Z,T,v,u,f,g,a,b,D,S,J,G,hv,hv',hu,hq,he,ht,hz,hft,hg,hd,
    ho,hS,hrel,hG,hh,hl⟩ := h
  refine ⟨V',Y',Z,T,v ≫ r,u ≫ i,f,g,a,b,D,S,J,G,inferInstance,by rw [Category.assoc,hr,hv'],
    by rw [Category.assoc,hi,hu],hq.paste_horiz hs,he,ht,hz,hft,hg,hd,ho,hS,hrel,hG,?_,hl⟩
  intro E P Q hQ hP he
  obtain ⟨P',hP'⟩ := liftPrime i P ⟨_,hP⟩
  rw [← hP']
  refine hh E P' Q hQ (i.isOpenEmbedding.injective ?_) he
  exact hP.trans (congrArg Subtype.val hP').symm

private theorem restricted (hp : p.Prime) (hr : InRange p X) (hf : Contraction π)
    (hq : QFactorial X) (hft : FanoType π) (hc : Completion π K C)
    (A : U.S.Opens) (ha : (A : Set U.S).Nonempty)
    (hx : ((π ⁻¹ᵁ A) : Set X.S).Nonempty) :
    let V := openPart U A ha
    let T := openPart X _ hx
    let f : T.S ⟶ V.S := π ∣_ A
    let i : T.S ⟶ X.S := (π ⁻¹ᵁ A).ι
    InRange p T ∧ Contraction f ∧ QFactorial T ∧ FanoType f ∧
      Completion f (divisor i K) (divisor i C) := by
  intro V T f i
  let r : V.S ⟶ U.S := A.ι
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (π ⁻¹ᵁ A).ι)
  have : IsOpenImmersion r := inferInstanceAs (IsOpenImmersion A.ι)
  have he : i ≫ π = f ≫ r := (morphismRestrict_ι π A).symm
  have ht := normalOpen i hc.2.1.2.1.1
  have hf' : Contraction f := contractionOpen hf A ha hx
  refine ⟨⟨hr.1,(openDim i).trans_lt hr.2⟩,hf',factorial i hq,?_,
    fun P => hc.1 (prime i P),openLC i rfl hq hc.2.1,openRel ht hf' he hc.2.2⟩
  obtain ⟨J,B,hk,hb,hamp⟩ := hft
  refine ⟨divisor i J,divisor i B,Session4.onOpenKlt i rfl ht hk,
    fun P => hb (prime i P),?_⟩
  have he' : Set.range i = π ⁻¹' Set.range r := by
    change Set.range (⇑(π ⁻¹ᵁ A).ι) = π ⁻¹' Set.range (⇑A.ι)
    rw [Scheme.Opens.range_ι,Scheme.Opens.range_ι]
    rfl
  rw [show -(divisor i J + divisor i B) = divisor i (-(J+B)) by ext; rfl]
  exact Session3.Open.ample i r he he' hamp


private theorem finish (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀) (hf : Contraction π)
    (hq : QFactorial X) (hft : FanoType π) (h : Threshold π D K C)
    (hd : Cut D) (hs : SmoothDivisor D) : SingleVertical π C := by
  let O : U.S.Opens := ⟨D.locusᶜ,isClosed_closure.isOpen_compl⟩
  obtain ⟨Y,g,J,G,S,hg,hq',hft',hS,ht,hG,⟨T,a,b,hT,he,hi,hj,hh⟩,hl⟩ :=
    specialize hp hr pr hd₀ hf hq hft h hd.baseSection (O := O) rfl
  refine ⟨U,X,Y,T,𝟙 _,𝟙 _,π,g,a,b,D,S,J,G,inferInstance,Category.id_comp _,Category.id_comp _,
    ?_,he,hT,hq',hft',hg,hs,⟨O,rfl,hi,hj⟩,hS,ht,hG,hh,hl⟩
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

set_option maxHeartbeats 1200000 in
theorem withBase (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀) (hf : Contraction π)
    (hq : QFactorial X) (hft : FanoType π) (hc : Completion π K C)
    (hd : Cut D) (hs : SmoothDivisor D) : SingleVertical π C := by
  obtain ⟨A,ha,hx,P,hP,h⟩ := (genericThreshold hp hf hc hd).shrink hf
    hc.2.1.2.1.1 hc.2.1.2.1.2.1
  obtain ⟨hr',hf',hq',hft',_⟩ := restricted hp hr hf hq hft hc A ha hx
  exact descend (Y := openPart X _ hx) (V := openPart U _ ha) rfl rfl
    (isPullback_morphismRestrict π A).flip
    (finish hp hr' pr ((openDim (X := openPart X _ hx) (π ⁻¹ᵁ A).ι).le.trans hd₀) hf' hq' hft' h (cutOpen A.ι hP hd) (smoothOpen A ha hP hs))

set_option maxHeartbeats 1200000 in
theorem build (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀) (hb : 0 < topologicalKrullDim U.S)
    (hf : Contraction π) (hq : QFactorial X) (hft : FanoType π)
    (hc : Completion π K C) : SingleVertical π C := by
  obtain ⟨A,ha,D,hs,hd⟩ := chooseBase hf.2.1 hb
  have hx : ((π ⁻¹ᵁ A) : Set X.S).Nonempty := by
    obtain ⟨z,hz⟩ := ha
    obtain ⟨x,hx⟩ := hf.2.2.1 z
    exact ⟨x,show π x ∈ A from hx.symm ▸ hz⟩
  obtain ⟨hr',hf',hq',hft',hc'⟩ := restricted hp hr hf hq hft hc A ha hx
  exact descend (Y := openPart X _ hx) (V := openPart U _ ha) rfl rfl
    (isPullback_morphismRestrict π A).flip
    (withBase hp hr' pr ((openDim (X := openPart X _ hx) (π ⁻¹ᵁ A).ι).le.trans hd₀) hf' hq' hft' hc' hd hs)


end BCHM.Bounded.Vertical
end
