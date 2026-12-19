module

public import BCHM.Types.Comparison
public import BCHM.Session3.FlipPositivity
import BCHM.Session2.BundlePositive
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.Lattice
import BCHM.Session2.Sections
import BCHM.Session1.SystemsTwists
import BCHM.Session3.AmpleModels
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Polarization on the affine bundle chart. Pulling a Cartier
equation and its inverse shows that sections generate at exactly the
preimage of the old generating open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Lattice Session3
variable {k : Type u} [Field k] {X W Y Z : Variety k} {N M : Divisor X}
  (R : Bundle N) {M' : Divisor R.T}

theorem pullCartier (hx : IsNormal X.S) (h : Restriction R.π M M') (hc : Cartier M) :
    Cartier M' := by
  intro y
  obtain ⟨t,ht⟩ := eqnAt hc (R.π y)
  have ha : Local ((1:ℕ) • M) (R.π y) t⁻¹ := by rw [one_smul];exact invertLocal ht
  have hn := inv_ne_zero (eqn_ne ht)
  have hg : GeneratesAt M 1 t⁻¹ (R.π y) := by
    obtain ⟨V,hV,_,he⟩ := ht
    refine ⟨hn,V,hV,fun P hp => ?_⟩
    rw [Nat.cast_one,one_mul,he P hp,ord,Scheme.ord_inv,Int.cast_neg,ord,neg_add_cancel]
  obtain ⟨V,hV,he⟩ := eqnGen ((R.pullGenerator hx h hc hn ha).mpr hg)
  exact ⟨V,_,hV,he⟩

theorem openLocal {U : Variety k} (j : Y.S ⟶ U.S) [IsOpenImmersion j] [IsDominant j]
    {D : Divisor U} {x : Y.S} {f : U.F} {n : ℤ} (h : Local (n • D) (j x) f) :
    Local (n • Open.divisor j D) x (dominantFunctionFieldMap j f) := by
  rcases h with h|h
  · exact .inl (by rw [h,map_zero])
  refine .inr fun P hp => ?_
  rw [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion,Finsupp.smul_apply,Open.coeff]
  have := h (Open.prime j P) (hp.map j.continuous)
  rw [Finsupp.smul_apply] at this
  exact this

theorem preimageAffine [IsAffine Z.S] (q : Y.S ⟶ Z.S) {O : Y.S.Opens}
    (ho : IsAffineOpen O) (V : Z.S.affineOpens) : IsAffineOpen (O ⊓ q ⁻¹ᵁ V.val) := by
  have : IsAffine O.toScheme := ho
  have : IsAffineHom (O.ι ≫ q) := isAffineHom_of_isAffine _
  have h := V.property.preimage (O.ι ≫ q)
  change IsAffineOpen (O.ι ⁻¹ᵁ q ⁻¹ᵁ V.val) at h
  rwa [← O.ι.isAffineOpen_iff_of_isOpenImmersion,O.ι.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι] at h

theorem ampleChartCartier [IsAffine W.S] [IsAffine Z.S] {π : X.S ⟶ W.S}
    (hx : IsNormal X.S) (h : Restriction R.π M M') (ha : AmpleCartier π M)
    (j : Y.S ⟶ R.T.S) [IsOpenImmersion j] [IsDominant j] (hj : j.opensRange = R.U₀)
    (q : Y.S ⟶ Z.S) : AmpleCartier q (Open.divisor j M') := by
  refine ⟨Open.cartier j (pullCartier R hx h ha.1),fun V x hx' => ?_⟩
  obtain ⟨m,s,O,hm,hs,ho,haO,hg⟩ := ha.2 ⟨⊤,isAffineOpen_top _⟩ (R.π (j x)) trivial
  have hs₀ := ((hg _).mp ho).2.1
  have ht (y : R.T.S) := sectionOn.mp hs (R.π y) trivial
  let A := j ⁻¹ᵁ R.π ⁻¹ᵁ O
  have hA : IsAffineOpen A := by
    unfold A
    rw [← j.isAffineOpen_iff_of_isOpenImmersion,j.image_preimage_eq_opensRange_inf,hj]
    exact (R.plus ⟨O,haO⟩ ⟨⟨_,ho⟩⟩).1
  refine ⟨m,dominantFunctionFieldMap j (R.ι s),A ⊓ q ⁻¹ᵁ V.val,hm,?_,⟨ho,hx'⟩,
    preimageAffine q hA V,fun y => ?_⟩
  · apply sectionOn.mpr
    intro y _
    have hu := R.pullLocal hx (restrictionNat h m) (y := j y) (ht _)
    simpa only [natCast_zsmul] using openLocal j (n := (m:ℤ)) (D := M') (x := y)
      (by simpa only [natCast_zsmul] using hu)
  change R.π (j y) ∈ O ∧ q y ∈ V.val ↔ _
  rw [hg,Open.generates,R.pullGenerator hx h ha.1 hs₀ (ht _)]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨trivial,h.2⟩,h.1⟩⟩

theorem ampleChart [IsAffine W.S] [IsAffine Z.S] {π : X.S ⟶ W.S}
    (hx : IsNormal X.S) (h : Restriction R.π M M') (ha : Ample π M) (hc : QCartier M)
    (j : Y.S ⟶ R.T.S) [IsOpenImmersion j] [IsDominant j] (hj : j.opensRange = R.U₀)
    (q : Y.S ⟶ Z.S) : QCartier (Open.divisor j M') ∧ Ample q (Open.divisor j M') := by
  obtain ⟨d,hd,ha⟩ := Session5.ampleMultiple (Bounded.rationalOfQCartier hc) ha
  have hu := ampleChartCartier R hx (restrictionNat h d) ha j hj q
  have he : Open.divisor j (d • M') = d • Open.divisor j M' := by
    ext P
    rw [Open.coeff,Finsupp.smul_apply,Finsupp.smul_apply,Open.coeff]
  rw [he] at hu
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨⟨d,hd,hu.1⟩,0,fun _ => (d:ℝ)⁻¹,fun _ => d • Open.divisor j M',
    fun _ => ⟨inv_pos.mpr hd',hu⟩,?_⟩
  simp only [Finset.univ_unique,Finset.sum_singleton,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,inv_mul_cancel₀ hd'.ne',one_smul]
  simp

end BCHM.Comparison.WallChart
end
