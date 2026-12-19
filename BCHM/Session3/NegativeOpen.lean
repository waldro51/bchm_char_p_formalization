module
public import BCHM.Session3.OpenDiscrepancy
public import BCHM.Session3.FlipPositivity
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Linarith

/-! Restricting a negative floor at a point of failure. If the numerical
space vanished on the open, the identity model would already be a flip. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Session3.Open
open Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {X W T Y : Variety k}

theorem nontrivial (b : Modification Y T) (hy : IsNormal Y.S) (hf : QFactorial Y)
    {A D : Divisor Y} (ha : Ample b.f A) (hd : ¬ Ample b.f D) : A ≠ 0 ∧ ¬ NumEq b.f A 0 := by
  rw [ampleConeCriterion b.f b.projective hy _ (realCartierOfFactorial hf D)] at hd
  push Not at hd
  obtain ⟨α,hα,hα',_⟩ := hd
  have hpos := (ampleConeCriterion b.f b.projective hy _ (realCartierOfFactorial hf A)).mp ha α hα hα'
  have hzero : α 0 = 0 := by
    have hu := Session1.cone_linear hy (realCartierOfFactorial hf 0) (realCartierOfFactorial hf 0) 1 hα
    simp only [one_smul,add_zero,one_mul] at hu
    linarith
  refine ⟨fun h => hpos.ne ((congrArg α h).trans hzero).symm,fun hn => ?_⟩
  rw [NumEq,sub_zero] at hn
  have he := Session1.cone_eq hn.1 (realCartierOfFactorial hf 0)
    (fun C hv => (hn.2 C hv).trans (Session1.degree_zero hy C).symm) hα
  exact hpos.ne (he.trans hzero).symm

theorem negative_with_prime (a : Modification X W) (b : Modification Y T)
    (i : Y.S ⟶ X.S) (j : T.S ⟶ W.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.toSpec = Y.toSpec) (hj : j ≫ W.toSpec = T.toSpec)
    (he : i ≫ a.f = b.f ≫ j) (hr : Set.range i = a.f ⁻¹' Set.range j)
    (hy : IsNormal Y.S) (hc : Contraction b.f)
    (K : Divisor X) (S : Prime X) (B : Divisor X) (h : NegativeFloor a K S B)
    (t : T.S) (ht : FailsAt a K (S.divisor+B) (j t)) :
    ∃ P : Prime Y, prime i P = S ∧ NegativeFloor b (divisor i K) P (divisor i B) ∧
      FailsAt b (divisor i K) (P.divisor+divisor i B) t := by
  obtain ⟨hq,hp,hB,hS,hlt,hs,_,hrk,hA,hD⟩ := h
  have hx := hp.1.2.1.1
  have hf := factorial i hq
  have hs' : Small b := by
    intro Q
    rw [← coheight_eq_of_isOpenImmersion j]
    change Order.coheight ((b.f ≫ j) Q.val) = 1
    rw [← he]
    exact hs (prime i Q)
  have hk := (proper i (G := divisor i K)).mpr ⟨realCartierOfFactorial hq K,fun _ => rfl⟩
  have hb := (proper i (G := divisor i (S.divisor+B))).mpr
    ⟨realCartierOfFactorial hq (S.divisor+B),fun _ => rfl⟩
  have hn : ¬ Ample b.f (divisor i K + divisor i (S.divisor+B)) := by
    intro ha
    exact ht j.opensRange ⟨t,rfl⟩ ⟨Y,T,i,j,b,_,_,inferInstance,inferInstance,hi,hj,he,
      hr,rfl,hk,hb,flip_self b hy hf hs' hc _ _ ha⟩
  have ha := ample i j he hr hA
  obtain ⟨h0,hnum⟩ := nontrivial b hy hf ha hn
  have hm : S ∈ Set.range (prime i) := by
    by_contra hm
    apply h0
    ext Q
    simp [Prime.divisor,show S ≠ prime i Q from fun e => hm ⟨Q,e.symm⟩]
  obtain ⟨P,rfl⟩ := hm
  have ep : divisor i (prime i P).divisor = P.divisor := by
    ext Q
    simp [Prime.divisor,Finsupp.single_apply,(prime i).injective.eq_iff]
  have eb : divisor i ((prime i P).divisor+B) = P.divisor + divisor i B := by
    rw [← ep]
    ext Q; rfl
  refine ⟨P,rfl,⟨hf,?_,fun Q => hB (prime i Q),hS,fun Q => hlt (prime i Q),hs',hc,
    rank hx hy hq i hi j he hrk ⟨_,hnum⟩,?_,?_⟩,?_⟩
  · rw [← eb]
    exact plt i hi hy hf hp
  · rw [← ep]
    rw [show -divisor i (prime i P).divisor = divisor i (-(prime i P).divisor) by ext; rfl]
    exact ha
  · rw [← ep]
    have eq : -(divisor i K + divisor i (prime i P).divisor + divisor i B) =
        divisor i (-(K+(prime i P).divisor+B)) := by ext Q; rfl
    rw [eq]; exact ample i j he hr hD
  · rw [← eb]
    intro V hv hflip
    exact ht (j ''ᵁ V) ⟨t,hv,rfl⟩ (flip_image a b i j hi hj he hr hk hb hflip)

theorem negative (a : Modification X W) (b : Modification Y T)
    (i : Y.S ⟶ X.S) (j : T.S ⟶ W.S) [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.toSpec = Y.toSpec) (hj : j ≫ W.toSpec = T.toSpec)
    (he : i ≫ a.f = b.f ≫ j) (hr : Set.range i = a.f ⁻¹' Set.range j)
    (hy : IsNormal Y.S) (hc : Contraction b.f)
    (K : Divisor X) (S : Prime X) (B : Divisor X) (h : NegativeFloor a K S B)
    (t : T.S) (ht : FailsAt a K (S.divisor+B) (j t)) :
    ∃ P : Prime Y, NegativeFloor b (divisor i K) P (divisor i B) ∧
      FailsAt b (divisor i K) (P.divisor+divisor i B) t := by
  obtain ⟨P,_,hP,ht'⟩ := negative_with_prime a b i j hi hj he hr hy hc K S B h t ht
  exact ⟨P,hP,ht'⟩

theorem restrict_failure (a : Modification X W)
    (K : Divisor X) (S : Prime X) (B : Divisor X) (h : NegativeFloor a K S B)
    (V : W.S.Opens) (t : V.toScheme) (ht : FailsAt a K (S.divisor+B) t.val) :
    ∃ (hv : ((a.f ⁻¹ᵁ V) : Set X.S).Nonempty)
      (b : Modification (openPart X _ hv) (openPart W V ⟨t.val,t.property⟩))
      (L G : Divisor (openPart X _ hv)) (P : Prime (openPart X _ hv)),
      NegativeFloor b L P G ∧ FailsAt b L (P.divisor+G) t := by
  obtain ⟨x,hx⟩ := Resolution.surjective a t.val
  have hv : ((a.f ⁻¹ᵁ V) : Set X.S).Nonempty :=
    ⟨x,show a.f x ∈ V by rw [hx]; exact t.property⟩
  have hc := h.2.2.2.2.2.2.1
  obtain ⟨b,hb⟩ := openModel a V ⟨t.val,t.property⟩ hv
  have hc' : Contraction b.f := hb.symm ▸ contractionOpen hc V ⟨t.val,t.property⟩ hv
  have he : (a.f ⁻¹ᵁ V).ι ≫ a.f = b.f ≫ V.ι := by rw [hb,morphismRestrict_ι]
  have hr : Set.range (a.f ⁻¹ᵁ V).ι = a.f ⁻¹' Set.range V.ι := by
    rw [Scheme.Opens.range_ι,Scheme.Opens.range_ι]; rfl
  obtain ⟨P,hP,ht'⟩ := negative a b (a.f ⁻¹ᵁ V).ι V.ι rfl rfl he hr
    (normalOpenPart X h.2.1.1.2.1.1 _) hc' K S B h t ht
  exact ⟨hv,b,_,_,P,hP,ht'⟩

end BCHM.Session3.Open
end
