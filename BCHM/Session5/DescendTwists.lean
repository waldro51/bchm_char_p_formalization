module

public import BCHM.Session5.Twists
public import BCHM.Session5.Relative

/-! Pullback and descent of actual equations modulo twists from the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
namespace BCHM.Session5
universe u
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}
variable {a : Modification Y X} {D G : Divisor X} {E F : Divisor Y}

theorem upEffective (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hd : PullsTo a D E) (hg : 0 ≤ G) (he : RelLinEq π D G) :
    ∃ J, 0 ≤ J ∧ RelLinEq (a.f ≫ π) E J := by
  obtain ⟨n, c, A, ha, hsum⟩ := he
  choose L hl hp using fun i => upTwist a hx hy (ha i)
  let T := ∑ i, c i • L i
  have ht : PullsTo a (D-G) T := by
    rw [hsum]
    exact sumPull _ _ hp
  have he' : PullsTo a G (E-T) := by
    simpa only [neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel] using
      pullbackLinear a _ _ _ _ hd ht (-1)
  exact ⟨E-T, fun P => (he' P).nonneg hx hg, n, c, L, hl, sub_sub_cancel _ _⟩

/-- Record the relation on primes surviving on the target. The divisor
upstairs need not come from the target and may have exceptional terms. -/
theorem downDifference (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (he : RelLinEq (a.f ≫ π) E F) :
    ∃ T, RelLinEq π T 0 ∧ PushesTo a (E-F) T := by
  obtain ⟨n, c, A, ha, hsum⟩ := he
  choose L hl hp using fun i => downTwist a hx hy (π := π) (ha i)
  refine ⟨∑ i, c i • L i, ⟨n, c, L, hl, sub_zero _⟩, ?_⟩
  rw [hsum]
  exact (sumPull _ _ hp).pushesTo hx hy

end BCHM.Session5
