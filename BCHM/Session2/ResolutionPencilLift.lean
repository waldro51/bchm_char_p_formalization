module

public import BCHM.Session2.AdjunctionAffine
public import BCHM.Session2.AdjunctionRestriction
public import BCHM.Session2.Residues
import BCHM.Session1.FrameRelations
import BCHM.Session1.Restriction
import BCHM.Session3.LocalFlips
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Uniform lifting of sections through the normalization of a prime.
Work on affine opens with equations for the weight and the prime itself.
The restrictions in a fixed rational frame ensure compatibility on every
overlap through the prime. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {P : Prime X}
    {D : Divisor X} {M : Divisor Y} {h n d : ℕ}

def Lift (ν : Normalization P Y) (D : Divisor X) (M : Divisor Y)
    (U : X.S.Opens) (h n d : ℕ) (s : Y.F) (f : X.F) : Prop :=
  IsSection D U (h*n*d) f ∧ RestrictsFunction ν.ι f (s^(h*d)) ∧
    ∀ y : Y.S, ν.ι y ∈ U → GeneratesAt M n s y → GeneratesAt D (h*n*d) f (ν.ι y)

private theorem numerator (ν : Normalization P Y)
    (U : X.S.Opens) [Nonempty (ν.ι ⁻¹ᵁ U)]
    {b : Y.F} (hb : EquationOn (h • M) (ν.ι ⁻¹ᵁ U) b)
    (s : Y.F) (hs : s ≠ 0) (hsec : IsSection M ⊤ n s) :
    ∃ u : Γ(Y.S,ν.ι ⁻¹ᵁ U), Y.S.germToFunctionField _ u = b^n * s^h ∧
      ∀ y : Y.S, ν.ι y ∈ U → GeneratesAt M n s y → y ∈ Y.S.basicOpen u := by
  have hE (Q : Prime Y) (hQ : Q.val ∈ ν.ι ⁻¹ᵁ U) :
      (ord Q (b^n*s^h) : ℝ) = h * ((ord Q s : ℝ) + n * M Q) := by
    have he := hb.2 Q hQ
    rw [Finsupp.nsmul_apply,nsmul_eq_mul] at he
    simp only [ord,Scheme.ord_mul (pow_ne_zero _ hb.1) (pow_ne_zero _ hs),
      Scheme.ord_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    unfold ord at he
    rw [← he]
    ring
  have h0 := mul_ne_zero (pow_ne_zero n hb.1) (pow_ne_zero h hs)
  obtain ⟨u,hu,_⟩ := regularInCodimensionOne ν.normal (ν.ι ⁻¹ᵁ U) (b^n*s^h) (fun Q hQ => by
    have hn := (unroundedSectionTest _ _ _ _ hs).mp hsec Q trivial
    have hge : (0 : ℝ) ≤ (ord Q (b^n*s^h) : ℝ) := by
      rw [hE Q hQ]
      exact mul_nonneg (Nat.cast_nonneg _) hn
    exact_mod_cast hge)
  refine ⟨u,hu,fun y hy hgen => ?_⟩
  obtain ⟨_,V,hv,hg⟩ := hgen
  obtain ⟨a,ha,he⟩ := germ_unit_of_order_zero ν.normal
    (V := (ν.ι ⁻¹ᵁ U) ⊓ V) (x := y) ⟨hy,hv⟩ _ h0 (fun Q hQ => by
      apply Int.cast_eq_zero (α := ℝ) |>.mp
      rw [hE Q hQ.1,hg Q hQ.2,mul_zero])
  apply (Y.S.mem_basicOpen u y hy).mpr
  have eq : Y.S.presheaf.germ _ y hy u = a := by
    apply IsFractionRing.injective (Y.S.presheaf.stalk y) Y.S.functionField
    rw [Y.S.algebraMap_germ_eq_germToFunctionField hy,hu,he]
  exact eq.symm ▸ ha

private theorem oneLift (ν : Normalization P Y)
    (U : X.S.Opens) [Nonempty U] [Nonempty (ν.ι ⁻¹ᵁ U)]
    {t : X.F} {b : Y.F} (ht : EquationOn (h • D) U t)
    (hb : EquationOn (h • M) (ν.ι ⁻¹ᵁ U) b) (he : RestrictsFunction ν.ι t b)
    (s : Y.F) (hs : s ≠ 0)
    (u : Γ(Y.S,ν.ι ⁻¹ᵁ U)) (hu : Y.S.germToFunctionField _ u = b^n*s^h)
    (hgen : ∀ y : Y.S, ν.ι y ∈ U → GeneratesAt M n s y → y ∈ Y.S.basicOpen u)
    (v : Γ(X.S,U)) (hv : ν.ι.app U v = u^d) :
    ∃ f : X.F, Lift ν D M U h n d s f := by
  let a := X.S.germToFunctionField U v
  have ha : RestrictsFunction ν.ι a ((b^n*s^h)^d) := by
    have h := Adjunction.restrictChart ν U v
    rw [hv,map_pow,hu] at h
    exact h
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz] at ha
    exact pow_ne_zero d (mul_ne_zero (pow_ne_zero _ hb.1) (pow_ne_zero _ hs))
      (restrictUnique ha ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩)
  let f := a * ((t^n)^d)⁻¹
  have hf : f ≠ 0 := mul_ne_zero ha0 (inv_ne_zero (pow_ne_zero _ (pow_ne_zero _ ht.1)))
  have hEq (Q : Prime X) (hQ : Q.val ∈ U) :
      (ord Q f : ℝ) + (h*n*d : ℕ) * D Q = (ord Q a : ℝ) := by
    have ho := ht.2 Q hQ
    rw [Finsupp.nsmul_apply,nsmul_eq_mul] at ho
    simp only [f,ord,Scheme.ord_mul ha0 (inv_ne_zero (pow_ne_zero _ (pow_ne_zero _ ht.1))),
      Scheme.ord_inv,Scheme.ord_pow,Int.cast_add,Int.cast_neg,Int.cast_mul,Int.cast_natCast,
      Nat.cast_mul]
    unfold ord at ho
    rw [← ho]
    ring
  refine ⟨f,(unroundedSectionTest _ _ _ _ hf).mpr (fun Q hQ => ?_),?_,fun y hy hg => ?_⟩
  · rw [hEq Q hQ]
    have h0 : X.S.presheaf.germ U Q.val hQ v ≠ 0 := by
      intro e
      apply ha0
      unfold a
      rw [← X.S.algebraMap_germ_eq_germToFunctionField hQ,e,map_zero]
    unfold a ord
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hQ]
    exact Int.cast_nonneg (Scheme.ord_algebraMap_nonneg h0)
  · have h' := restrictMul ha (restrict_inv (restrictPow (restrictPow he n) d)
      (pow_ne_zero _ (pow_ne_zero _ hb.1)))
    rw [mul_pow,mul_comm ((b^n)^d),mul_assoc,mul_inv_cancel₀
      (pow_ne_zero _ (pow_ne_zero _ hb.1)),mul_one,← pow_mul s] at h'
    exact h'
  · have hunit : ν.ι y ∈ X.S.basicOpen v := by
      change y ∈ ν.ι ⁻¹ᵁ X.S.basicOpen v
      rw [ν.ι.preimage_basicOpen,hv]
      apply (Y.S.mem_basicOpen _ y hy).mpr
      rw [map_pow]
      exact ((Y.S.mem_basicOpen _ y hy).mp (hgen y hy hg)).pow _
    refine ⟨hf,X.S.basicOpen v,hunit,fun Q hQ => ?_⟩
    rw [hEq Q (X.S.basicOpen_le v hQ)]
    have ho := Scheme.ord_eq_zero_of_mem_basicOpen ⟨Q.val,X.S.basicOpen_le v hQ⟩ hQ
    change Scheme.ord a Q.val = 0 at ho
    simp [ord,ho]


theorem finiteSections (π : Y.S ⟶ W.S) [IsAffine W.S]
    (hs : SemiampleQ π M) :
    ∃ (n r : ℕ) (s : Fin r → Y.F), 0 < n ∧ Cartier (n • M) ∧ (∀ i, s i ≠ 0) ∧
      (∀ i, IsSection M ⊤ n (s i)) ∧ ∀ y : Y.S, ∃ i, GeneratesAt M n (s i) y := by
  obtain ⟨n,hn,hc,h⟩ := hs
  choose f hsect hf U hu he using fun y => h ⟨⊤,isAffineOpen_top _⟩ y trivial
  have := Y.compact
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover (fun y => (U y : Set Y.S))
    (fun y => (U y).isOpen) fun y _ => Set.mem_iUnion.mpr ⟨y,hu y⟩
  let e := (Fintype.equivFin S).symm
  refine ⟨n,_,fun i => f (e i),hn,hc,fun i => hf _,fun i => ?_,fun y => ?_⟩
  · exact (unroundedSectionTest _ _ _ _ (hf _)).mpr fun Q _ => by
      simpa [nsmul_eq_mul] using (unroundedSectionTest _ _ _ _ (hf _)).mp
        (hsect (e i)) Q trivial
  · obtain ⟨z,hz,hy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ y))
    obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
    refine ⟨i,?_⟩
    dsimp only
    rw [hi]
    exact ⟨hf _,U z,hy,fun Q hQ => by simpa [nsmul_eq_mul] using he z Q hQ⟩

theorem liftChart {p : ℕ} [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    (ν : Normalization P Y) (hl : Adjunction.LiftInTwo ν) (hq : QCartier P.divisor)
    (hz : D P = 0) (hc : Cartier (h • D))
    (he : ∀ Q : Prime Y, ∃ (a : X.F) (b : Y.F), LocalEquation (h • D) (ν.ι Q.val) a ∧
      RestrictsFunction ν.ι a b ∧ b ≠ 0 ∧ (h : ℝ)*M Q = (ord Q b : ℝ))
    {r : ℕ} (s : Fin r → Y.F) (hs : ∀ i, s i ≠ 0) (hsec : ∀ i, IsSection M ⊤ n (s i))
    (x : P.locus) :
    ∃ (U : X.S.Opens) (m : ℕ), x.val ∈ U ∧ 0 < m ∧
      ∀ d : ℕ, m ∣ d → ∀ i, ∃ f, Lift ν D M U h n d (s i) f := by
  obtain ⟨k',hk,hk'⟩ := hq
  obtain ⟨V,t,hV,ht,ht'⟩ := hc x
  obtain ⟨A,w,hA,hw,hw'⟩ := hk' x
  obtain ⟨U,hU,hu,hle⟩ := exists_isAffineOpen_mem_and_subset
    (show x.val ∈ V ⊓ A from ⟨hV,hA⟩)
  have hP := (specializes_iff_mem_closure.mpr x.property).mem_open U.isOpen hu
  have : Nonempty U := ⟨⟨_,hu⟩⟩
  have : Nonempty (ν.ι ⁻¹ᵁ U) := ⟨⟨genericPoint Y.S,
    show ν.ι (genericPoint Y.S) ∈ U by rwa [ν.generic]⟩⟩
  have ho : ord P t = 0 := by
    have h := ht' P (hle hP).1
    simpa [hz] using h.symm
  obtain ⟨b,hb,hb0⟩ := Adjunction.restrictionOfOrder hx ν.generic ht ho
  have hEq : EquationOn (h • D) U t := ⟨ht,fun Q hQ => ht' _ (hle hQ).1⟩
  have hEq' : EquationOn (h • M) (ν.ι ⁻¹ᵁ U) b := by
    refine ⟨hb0,fun Q hQ => ?_⟩
    obtain ⟨a,c,hc,hac,hc0,heq⟩ := he Q
    have ha : a ≠ 0 := by obtain ⟨_,_,ha,_⟩ := hc; exact ha
    have hco : ord Q b = ord Q c := order_agreement (t := 1) hx Q ⟨U,hQ,hEq⟩ hc ha
      (by simpa using hb) (by simpa using hac) hc0
    rw [Finsupp.nsmul_apply,nsmul_eq_mul,hco,heq]
  choose u hu' hg using fun i => numerator ν U hEq' (s i) (hs i) (hsec i)
  choose e v hv using fun i => Adjunction.chartPowers hp hx ν hl hU hP
    k' hk w hw (fun Q hQ => hw' _ (hle hQ).2) (u i)
  refine ⟨U,∏ i, p^(e i),hu,Finset.prod_pos (fun i _ => pow_pos hp.pos _),
    fun d hd i => ?_⟩
  obtain ⟨l,rfl⟩ := (Finset.dvd_prod_of_mem (fun i => p^(e i))
    (Finset.mem_univ i)).trans hd
  exact oneLift ν U hEq hEq' hb (s i) (hs i) (u i) (hu' i) (hg i)
    (v i ^ l) (by rw [map_pow,hv,pow_mul])


end BCHM.Comparison.PencilReturn
end
end
