module

public import BCHM.Session4.FibreBig
import BCHM.Session2.Sections

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1
variable {k : Type u} [Field k] {d : ℕ} {X Y : Variety k}
  {L : Line X.S} {π : X.S ⟶ Y.S} {D : Divisor X}

/-- A relatively big Cartier presentation supplies an ample gap
after clearing denominators. Its complement has smaller dimension. -/
theorem generatedOfBig [IsAlgClosed k] {p : ℕ} [CharP k p] (hchar : p.Prime)
    (ih : ConnectedCase k d) [IsAffine Y.S] (hx : IsNormal X.S) (hp : ProjectiveOver π)
    (hd : topologicalKrullDim X.S ≤ (d+1 : ℕ)) (hD : Cartier D)
    (hL : Presents L D) (hf : ∀ y, Fibrewise π L y) (hb : Big π D) :
    SemiPull π L (𝟙 X.S) := by
  have hrat : RationalDiv D := by
    intro P
    obtain ⟨_,t,hi,_,he⟩ := hD P.val
    exact ⟨ord P t,by rw [Rat.cast_intCast,he P hi]⟩
  obtain ⟨m,A,hm,hA,hle⟩ := bigAmpleIndex hrat hb
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let E := D - (m : ℝ)⁻¹ • A
  have hE : QCartier E := by
    refine ⟨m,hm,?_⟩
    unfold E
    rw [smul_sub,← Nat.cast_smul_eq_nsmul ℝ m ((m : ℝ)⁻¹ • A),smul_inv_smul₀ hm'.ne',
      sub_eq_add_neg]
    exact cartier_add (Comparison.cartierNat hD m) (cartier_neg hA.1)
  have hpos : 0 ≤ E := by
    apply sub_nonneg.mpr
    have he := smul_le_smul_of_nonneg_left hle (inv_pos.mpr hm').le
    rwa [← Nat.cast_smul_eq_nsmul ℝ m D,inv_smul_smul₀ hm'.ne'] at he
  have hample : Ample π (D-E) := by
    refine ⟨0,fun _ => (m : ℝ)⁻¹,fun _ => A,fun _ => ⟨inv_pos.mpr hm',hA⟩,?_⟩
    simp [E]
  have hn := Fibrewise.nef hx hp hD hL hf
  obtain ⟨T,i,n,hi,hr,hn',hg⟩ := supportGeneration ih hp hd hf E
  have hg' := generatedOnOfLine hx hr (m := 1) one_pos
    (D := D) (by simpa using hL) hn' hg
  exact semiPullOfSemiample hx hL (Comparison.frobeniusExtension hchar hx π hp inferInstance D E
    ⟨1,one_pos,by simpa using hD⟩ hn hE hpos hample hg')

end BCHM.BPF
end
