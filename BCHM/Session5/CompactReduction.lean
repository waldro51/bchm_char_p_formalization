module

public import BCHM.Session5.CompactBoundary
public import BCHM.Session5.Reserve

/-! Reduce relative nonvanishing to pairs on projective total spaces.
After resolving, compactify the strict boundary over a projective completion
of the base. Relative positivity only uses the original generic fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.CompactPair
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem reduce {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (hπ : ProjectiveOver π) (hx : QFactorial X) {K B : Divisor X}
    (hk : KltPair K B) (hb : Big π B) (hd : PseudoEffective π (K+B))
    (ih : ∀ (T V : Variety k) (f : T.S ⟶ V.S), InRange p T →
      topologicalKrullDim T.S = topologicalKrullDim X.S → ProjectiveOver f →
      Function.Surjective f → IsHProjective T.toSpec → QFactorial T → ∀ A G : Divisor T,
      KltPair A G → Big f G → PseudoEffective f (A+G) → EffectiveOver f (A+G)) :
    EffectiveOver π (K+B) := by
  refine reduceStrict hp hr hπ hx hk hb hd ?_
  intro W Y g hw hdim hg hs Z hz A G hG _ hkg hbg hpe
  obtain ⟨M⟩ := compact hp hg hs hkg.1.1 Z hz
  obtain ⟨L,hL,e⟩ := M.extendCanonical hkg.1.2.1
  have ht : InRange p M.T := ⟨hw.1,M.dimension.trans_lt hw.2⟩
  have hq : QFactorial M.T := Regular.factorial M.normal (fun x => (M.strict x).1)
  have hkl := M.klt hz hkg hG hL
  have hbl : Big M.g (M.extend G) := M.big hg hkg.1.1 _ (by rw [M.restrict_extend]; exact hbg)
  have eq : openDiv M.i (L + M.extend G) = A + G := by
    calc
      _ = openDiv M.i L + openDiv M.i (M.extend G) := by
        ext P
        simp only [openDiv_apply,Finsupp.add_apply]
      _ = A + G := by rw [e,M.restrict_extend]
  have hl := M.pseudo hkg.1.1 (L + M.extend G) hkl.1.2.2 (by rw [eq]; exact hpe)
  have h := ih M.T M.V M.g ht (M.dimension.trans hdim) M.projective M.onto M.proper hq _ _ hkl hbl hl
  rw [← eq]
  exact (M.effective_iff hkg.1.1 _).mp h

end BCHM.NV.CompactPair
end
