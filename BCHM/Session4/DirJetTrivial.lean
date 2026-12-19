module

public import BCHM.BasePointFreeStages
import BCHM.Session1.Restriction
import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! A common rational frame on an entire neighbourhood of the fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Jets
variable {k : Type u} [Field k] {X Y W U : Variety k}
    {π : X.S ⟶ U.S} {L : Divisor X} {R : Quotient π L}

/-- A representative of the Cartier pullback can differ from the
literal pullback by a principal divisor. The same correction works
on the whole preimage of a chosen Cartier chart. -/
private theorem frameOverChart {f : W.S ⟶ Y.S} (hy : IsNormal Y.S)
    (hf : Function.Surjective f) {D : Divisor Y} {G : Divisor W}
    (h : RestrictsCartier f D G) (z : Y.S) :
    ∃ (V : Y.S.Opens) (g : W.F), z ∈ V ∧ EquationOn G (f ⁻¹ᵁ V) g := by
  obtain ⟨hd,_,t,s,ht,hs,he⟩ := h
  obtain ⟨V,a,hV,ha⟩ := hd z
  obtain ⟨x,hx⟩ := hf z
  have hη : f (genericPoint W.S) ∈ V :=
    ((genericPoint_specializes x).map f.continuous).mem_open V.isOpen (hx.symm ▸ hV)
  obtain ⟨g,hg,hg0⟩ := Session1.restrict_ratio hy ⟨V,hη,ha⟩ ht
  refine ⟨V,s*g,hV,mul_ne_zero hs hg0,fun Q hQ => ?_⟩
  obtain ⟨v,b,hv,hb,hb0,hord⟩ := he Q
  have ho := Session1.order_agreement hy Q hv ⟨V,hQ,ha⟩ ha.1 hb hg hg0
  rw [hord,ord,ord,Scheme.ord_mul hs hb0,Scheme.ord_mul hs hg0]
  change ((ord Q s + ord Q b : ℤ) : ℝ) = (ord Q s + ord Q g : ℤ)
  rw [ho]

/-- Descend the chart along the graph by comparing the coefficients
at strict transforms. The frame is independent of the point in the fibre. -/
private theorem quotientFrame (hx : IsNormal X.S) (A : LocalStart R) :
    ∃ (m : ℕ) (V : A.U.S.Opens) (u : X.F), 0 < m ∧ A.z ∈ V ∧ u ≠ 0 ∧
      ∀ y ∈ A.f ⁻¹ᵁ V, LocalEquation (m • L) (A.i y) u := by
  obtain ⟨D,hD,m,G,hm,hG,t,ht⟩ := R.desc
  obtain ⟨B,g,hB,hg⟩ := frameOverChart R.contraction.2.1 R.contraction.2.2.1 hG R.z
  let V := A.j ⁻¹ᵁ B
  let u := R.a.pull.symm (t*g)
  have hu : u ≠ 0 := (map_ne_zero _).mpr (mul_ne_zero ht.1 hg.1)
  have hz : A.z ∈ V := by
    change A.j A.z ∈ B
    rwa [A.centre]
  refine ⟨m,V,u,hm,hz,hu,fun y hy => ?_⟩
  have := A.openSource.1
  let O : X.S.Opens := ⟨A.i '' (A.f ⁻¹ᵁ V : Set A.X₀.S),
    A.i.isOpenEmbedding.isOpenMap _ (A.f ⁻¹ᵁ V).isOpen⟩
  refine ⟨O,⟨y,hy,rfl⟩,hu,fun P hP => ?_⟩
  obtain ⟨x,hx',hxi⟩ : ∃ x ∈ A.f ⁻¹ᵁ V, A.i x = P.val := hP
  obtain ⟨Q,hQ⟩ := (R.a.primeOver hx P).exists
  have hQB : R.b Q.val ∈ B := by
    rw [A.original.2 Q.val x (hQ.trans hxi.symm)]
    exact hx'
  have he := ht.2 Q
  rw [Finsupp.sub_apply,Finsupp.smul_apply,hD.pushesTo hx R.normal P Q hQ,hg.2 Q hQB] at he
  rw [Finsupp.smul_apply,← R.a.ord_pull hx R.normal Q P hQ u,
    show R.a.pull u = t*g from R.a.pull.apply_symm_apply _,ord,Scheme.ord_mul ht.1 hg.1,
    Int.cast_add]
  exact sub_eq_iff_eq_add.mp he

/-- Clear both the index of L and the index in the descent relation,
then use one rational function on the whole selected neighbourhood. -/
theorem localTrivialization (hx : IsNormal X.S) (A : LocalStart R) (hq : QCartier L) :
    ∃ m : ℕ, 0 < m ∧ Cartier (m • L) ∧ ∃ (V : A.U.S.Opens) (u : X.F),
      A.z ∈ V ∧ u ≠ 0 ∧ ∀ y ∈ A.f ⁻¹ᵁ V, LocalEquation (m • L) (A.i y) u := by
  obtain ⟨m,V,u,hm,hV,hu,h⟩ := quotientFrame hx A
  obtain ⟨d,hd,hc⟩ := hq
  have hdm : Cartier ((d*m) • L) := by
    rw [Nat.mul_comm,mul_smul]
    exact Comparison.cartierNat hc m
  refine ⟨d*m,Nat.mul_pos hd hm,hdm,V,u^d,hV,pow_ne_zero d hu,fun y hy => ?_⟩
  obtain ⟨O,ho,_,he⟩ := h y hy
  refine ⟨O,ho,pow_ne_zero d hu,fun P hP => ?_⟩
  rw [mul_smul,Finsupp.smul_apply,nsmul_eq_mul,he P hP,ord,ord,Scheme.ord_pow,
    Int.cast_mul,Int.cast_natCast]

end BCHM.BPF.Jets
end
