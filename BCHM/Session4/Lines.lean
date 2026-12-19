module

public import BCHM.Types.BasePointFree
public import BCHM.Divisors

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

private theorem quotientSection (hx : IsNormal X.S) {D : Divisor X}
    {V W : X.S.Opens} {a b : X.F} (ha : EquationOn D V a) (hb : EquationOn D W b)
    [Nonempty (V ⊓ W : X.S.Opens)] :
    ∃ s : Γ(X.S, V ⊓ W), X.S.germToFunctionField _ s = a/b := by
  apply (regularInCodimensionOne hx (V ⊓ W) (a/b) ?_).exists
  intro P hP
  have he : ord P a = ord P b := Int.cast_injective (α := ℝ)
    ((ha.2 P hP.1).symm.trans (hb.2 P hP.2))
  unfold ord at *
  rw [Scheme.ord_div _ ha.1 hb.1, he, sub_self]

theorem quotientUnit (hx : IsNormal X.S) {D : Divisor X}
    {V W : X.S.Opens} {a b : X.F} (ha : EquationOn D V a) (hb : EquationOn D W b) :
    ∃ s : Γ(X.S, V ⊓ W)ˣ, ∀ [Nonempty (V ⊓ W : X.S.Opens)],
      X.S.germToFunctionField _ s.val = a/b := by
  by_cases h : Nonempty (V ⊓ W : X.S.Opens)
  · obtain ⟨s, hs⟩ := quotientSection hx ha hb
    obtain ⟨t, ht⟩ := (regularInCodimensionOne hx (V ⊓ W) (b/a) (by
      intro P hP
      have he : ord P b = ord P a := Int.cast_injective (α := ℝ)
        ((hb.2 P hP.2).symm.trans (ha.2 P hP.1))
      unfold ord at *
      rw [Scheme.ord_div _ hb.1 ha.1, he, sub_self])).exists
    have hst : s * t = 1 := by
      apply X.S.germToFunctionField_injective (V ⊓ W)
      rw [map_mul, hs, ht, map_one, div_mul_div_cancel₀ hb.1, div_self ha.1]
    exact ⟨⟨s, t, hst, (mul_comm _ _).trans hst⟩, fun [_] => hs⟩
  · exact ⟨1, by intro h'; exact (h h').elim⟩

set_option backward.isDefEq.respectTransparency false in
/-- The local rational equations define an actual line bundle. Products
of transition units are checked in the function field via the stalk. -/
theorem lineOfCartier (hx : IsNormal X.S) {D : Divisor X} (hd : Cartier D) :
    ∃ L : Line X.S, Presents L D := by
  choose V f hV hf he using hd
  have eq (i : X.S) : EquationOn D (V i) (f i) := ⟨hf i, he i⟩
  choose u hu using fun i j => quotientUnit hx (eq i) (eq j)
  have cover : iSup V = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hV x⟩
  refine ⟨⟨X.S, V, cover, u, ?_⟩, f, eq, hu⟩
  intro i j x h l hl
  have : Nonempty (V i ⊓ V j : X.S.Opens) := ⟨⟨x, h⟩⟩
  have : Nonempty (V j ⊓ V l : X.S.Opens) := ⟨⟨x, h.2, hl⟩⟩
  have : Nonempty (V i ⊓ V l : X.S.Opens) := ⟨⟨x, h.1, hl⟩⟩
  apply IsFractionRing.injective (X.S.presheaf.stalk x) X.S.functionField
  simp only [map_mul, Scheme.algebraMap_germ_eq_germToFunctionField, hu i j, hu j l,
    hu i l, div_mul_div_cancel₀ (hf j)]

theorem semiOnEmpty (hx : IsNormal X.S) {L : Divisor X} (hl : QCartier L) :
    SemiOn π L ∅ := by
  obtain ⟨m, hm, hc⟩ := hl
  obtain ⟨P, hp⟩ := lineOfCartier hx hc
  refine ⟨m, P, ∅, Scheme.emptyTo X.S, hm, hp, inferInstance, ?_, ?_, 1, one_pos,
    fun _ x => isEmptyElim x⟩
  · have : ∀ x : (∅ : Scheme.{u}), _root_.IsReduced ((∅ : Scheme.{u}).presheaf.stalk x) :=
      fun x => isEmptyElim x
    exact isReduced_of_isReduced_stalk _
  · exact Set.range_eq_empty _

end BCHM.BPF
end
end
