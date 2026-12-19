module

public import BCHM.Session2.SourceWeight
public import BCHM.Session2.TraceParameters
public import BCHM.Session2.Coefficients
import BCHM.Session1.Linear
import BCHM.Session3.GStepsSupport
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A Cartier divisor with prescribed value at one prime and strict
lower bounds at finitely many other divisorial valuations. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}
  {H : Divisor X}

theorem sameCentre (hx : IsNormal X.S) (a : Modification Y X)
    (P : Prime Y) (E : Prime X) (h : a.f P.val ⤳ E.val) : a.f P.val = E.val := by
  obtain ⟨V, hv, hi⟩ := a.isoAtPrime hx E
  let x : (a.f ⁻¹ᵁ V).toScheme := ⟨P.val, h.mem_open V.isOpen hv⟩
  have hc : Order.coheight (a.f P.val) = 1 := by
    symm
    calc
      1 = Order.coheight ((a.f ⁻¹ᵁ V).ι x) := P.property.symm
      _ = Order.coheight x := coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι
      _ = Order.coheight ((a.f ∣_ V) x) :=
        (coheight_eq_of_isOpenImmersion (a.f ∣_ V)).symm
      _ = Order.coheight (a.f x.val) := by
        rw [← morphismRestrict_base_coe a.f V x]
        exact (coheight_eq_of_isOpenImmersion V.ι).symm
  exact congrArg Subtype.val (samePrime (P := ⟨a.f P.val,hc⟩) (E := E) h)

private theorem avoid [IsAffine U.S] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (a : Modification Y X) (h : Ample π H) (E : Prime X) (s : Finset (Prime Y)) :
    ∃ (D : Divisor X) (G : Divisor Y), Cartier D ∧ D E = 0 ∧ PullsTo a D G ∧ 0 ≤ G ∧
      ∀ P ∈ s, a.f P.val ≠ E.val → 0 < G P := by
  let B : Closeds X.S := ⟨⋃ P ∈ s.filter (fun P => a.f P.val ≠ E.val),
    closure {a.f P.val}, isClosed_biUnion_finset (fun _ _ => isClosed_closure)⟩
  let I := Scheme.IdealSheafData.vanishingIdeal B
  have hB : E.val ∉ (I.support : Set X.S) := by
    unfold I
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    intro he
    obtain ⟨P,hP,hPE⟩ := Set.mem_iUnion₂.mp he
    exact (Finset.mem_filter.mp hP).2 (sameCentre hx a P E (specializes_iff_mem_closure.mpr hPE))
  obtain ⟨r,c,L,hL,_⟩ := h
  obtain ⟨m,f,_,⟨hf,V,hV,he⟩,hsec,haway⟩ := awaySection hx (hL 0).2 E.val hB
  obtain ⟨F,hF,_⟩ := principalExists f hf
  let D := F + m • L 0
  have hd : Cartier D := cartierAdd
    (show Cartier F from fun _ => ⟨⊤,f,trivial,hf,fun P _ => hF.2 P⟩)
    (cartierNat (hL 0).2.1 _)
  have heq (P : Prime X) : D P = (ord P f : ℝ) + m * L 0 P := by
    simp only [D,Finsupp.add_apply,hF.2,Finsupp.smul_apply,nsmul_eq_mul]
  have hnn : 0 ≤ D := fun P => (hsec P).trans_eq (heq P).symm
  obtain ⟨G,hG,_⟩ := hd.pull hx a
  have hn : 0 ≤ G := fun P => (hG P).nonneg hx hnn
  refine ⟨D,G,hd,(heq E).trans (he E hV),hG,hn,fun P hP hp => ?_⟩
  have hm : a.f P.val ∈ (I.support : Set X.S) := by
    unfold I
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact Set.mem_iUnion₂.mpr ⟨P,Finset.mem_filter.mpr ⟨hP,hp⟩,subset_closure rfl⟩
  have hs : P.val ∈ support G := by
    rw [Graphs.pull_support_eq hx hy (show QCartier D from ⟨1, one_pos, by simpa using hd⟩) hnn hG]
    by_contra hnot
    let W : X.S.Opens := ⟨(support D)ᶜ, (Graphs.support_closed D).isOpen_compl⟩
    refine haway _ ⟨hf,W,hnot,fun Q hQ => ?_⟩ hm
    rw [← heq]
    exact Classical.byContradiction fun hu => hQ (Graphs.support_of_coeff hu)
  obtain ⟨Q,hQ,hQP⟩ := Set.mem_iUnion₂.mp hs
  obtain rfl := samePrime (P := Q) (E := P) (specializes_iff_mem_closure.mpr hQP)
  exact lt_of_le_of_ne (hn _) (Finsupp.mem_support_iff.mp hQ).symm

/-- Only the strict transform of E keeps a prescribed coefficient. The
other bounds can be made strict on any prescribed finite set. -/
theorem prescribe [IsAffine U.S] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (a : Modification Y X) (h : Ample π H) (E : Prime X) (z : ℤ)
    (R : Divisor Y) (s : Finset (Prime Y))
    (hz : ∀ P, a.f P.val = E.val → R P < (z : ℝ)) :
    ∃ (D : Divisor X) (G : Divisor Y), Cartier D ∧ D E = (z : ℝ) ∧ PullsTo a D G ∧
      R ≤ G ∧ ∀ P ∈ s, R P < G P := by
  have := primeDVR hx E
  obtain ⟨v,hv⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk E.val)
  let t := algebraMap (X.S.presheaf.stalk E.val) X.S.functionField v
  have ht : t ≠ 0 := Scheme.algebraMap_functionField_ne_zero hv.ne_zero
  have ho : ord E t = 1 := Scheme.ord_algebraMap_irreducible hv
  obtain ⟨F,hF,_⟩ := principalExists (t^z) (zpow_ne_zero _ ht)
  have hc : Cartier F := fun _ => ⟨⊤,_,trivial,hF.1,fun P _ => hF.2 P⟩
  have he : F E = (z : ℝ) := by
    rw [hF.2,ord,Scheme.ord_zpow,show Scheme.ord t E.val = 1 from ho,mul_one]
  obtain ⟨L,hL,_⟩ := hc.pull hx a
  let S := s ∪ R.support ∪ L.support
  obtain ⟨D,G,hd,hde,hg,hn,hpos⟩ := avoid hx hy a h E S
  let b (P : Prime Y) := |R P - L P| / G P
  obtain ⟨N,hN⟩ := exists_nat_gt (∑ P ∈ S, b P)
  have hs (P : Prime Y) (hp : P ∈ S) : R P < (L + N • G) P := by
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul]
    by_cases hh : a.f P.val = E.val
    · rw [hL.pushesTo hx hy E P hh,he]
      exact (hz P hh).trans_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hn P)))
    rw [← sub_lt_iff_lt_add']
    refine lt_of_le_of_lt (le_abs_self _) ((div_lt_iff₀ (hpos P hp hh)).mp ?_)
    exact lt_of_le_of_lt (Finset.single_le_sum (f := b)
      (fun Q _ => div_nonneg (abs_nonneg _) (hn Q)) hp) hN
  refine ⟨F+N • D,L+N • G,cartierAdd hc (cartierNat hd _),by simp [hde,he],
    fun P => ?_,fun P => ?_,fun P hp => hs P (by simp [S,hp])⟩
  · rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    have hl := coeffSmul (hg P) (N : ℝ)
    rw [Nat.cast_smul_eq_nsmul] at hl
    exact coeffAdd (hL P) hl
  · by_cases hp : P ∈ S
    · exact (hs P hp).le
    have hR : R P = 0 := Finsupp.notMem_support_iff.mp (fun hr => hp (by simp [S,hr]))
    have hL0 : L P = 0 := Finsupp.notMem_support_iff.mp (fun hl => hp (by simp [S,hl]))
    rw [hR,Finsupp.add_apply,hL0,zero_add,Finsupp.smul_apply,nsmul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hn P)

end BCHM.Comparison
end
