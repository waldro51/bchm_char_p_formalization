module

public import BCHM.Session5.StrictClosure
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.Tactic.NormNum

/-! Resolve a compactification without changing the given strict open subset. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.CompactPair
variable {k : Type u} [Field k] {X Y V : Variety k}

theorem strict_ne_top (Z : Closeds X.S) (hs : ∀ x, StrictAt X.S Z x) : Z ≠ ⊤ := by
  intro e
  subst Z
  obtain ⟨_,A,h,n,t,I,hd,_,he⟩ := hs (genericPoint X.S)
  rw [ringKrullDim_stalk_eq_coheight,Order.coheight_eq_zero.mpr
    (show IsMax (genericPoint X.S) from fun y _ => Scheme.le_iff_specializes.mpr
      (genericPoint_specializes y))] at hd
  have hn : n = 0 := by exact_mod_cast hd.symm
  subst n
  have hi : I = ∅ := Finset.eq_empty_of_forall_notMem fun a => Fin.elim0 a
  rw [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot,
    hi,Finset.prod_empty,Ideal.span_singleton_one] at he
  change Ideal.map _ (⊥ : Ideal Γ(X.S,A.val)) = ⊤ at he
  rw [Ideal.map_bot] at he
  exact bot_ne_top he

theorem extend_strict [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (i : X.S ⟶ Y.S) [IsOpenImmersion i] (hy : IsNormal Y.S)
    (Z : Closeds X.S) (hs : ∀ x, StrictAt X.S Z x) :
    ∃ (T : Variety k) (a : Modification T Y) (l : X.S ⟶ T.S) (B : Closeds T.S),
      IsNormal T.S ∧ IsOpenImmersion l ∧ l ≫ a.f = i ∧
      (∀ x ∈ Z, l x ∈ B) ∧ ∀ t, StrictAt T.S B t := by
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let D : Closeds Y.S := .closure (i '' Z)
  have hd : D ≠ ⊤ := by
    intro e
    apply strict_ne_top Z hs
    apply Closeds.ext
    rw [← Z.isClosed.closure_eq, i.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
    change i ⁻¹' (D : Set Y.S) = _
    rw [e]
    rfl
  let M : Markings Y := ⟨{D},fun z h => (Finset.mem_singleton.mp h).symm ▸ hd,
    ∅,by simp,∅,∅,by simp⟩
  have hm : M.closedUnion = D := by simp [M,Markings.closedUnion]
  have hg : M.GoodOn i.opensRange := by
    refine ⟨?_,by simp [M],by simp [M],by simp [M]⟩
    rintro _ ⟨x,rfl⟩
    rw [hm]
    exact strict_image i Z x (hs x)
  obtain ⟨T,a,ha,ht,_,_,_,⟨B,hB,_,hb⟩,_⟩ := simultaneousResolution hfrob hy M i.opensRange hg
  obtain ⟨l,hl,he⟩ := lift_open i a.f ha
  refine ⟨T,a,l,B,ht,hl,he,fun x hx => hB ?_,hb⟩
  change (l ≫ a.f) x ∈ M.closedUnion
  rw [he,hm]
  exact subset_closure ⟨x,hx,rfl⟩

end BCHM.NV.CompactPair
end
