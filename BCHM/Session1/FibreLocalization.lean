module

public import BCHM.Session1.FibreTransfer
public import BCHM.Session1.FibreWeil
public import BCHM.Session1.FibreOperatorFrame
import BCHM.Session1.IntegralChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharP.Algebra

/-! Divisors on the ordinary generic fibre. Its local rings are unchanged.
The Cartier operator of a rational top form on the source gives an operator
on the fibre with the same regularity threshold and sharp witnesses at
every prime. This formulation works over the imperfect generic point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Generic
open Session1 Session1.Transport

variable {k Ω : Type u} [Field k] [Field Ω] {X U : Variety k}
  {T : Variety Ω} {π : X.S ⟶ U.S} {F : Normalized π T}

private theorem splitField {L M : Type u} [Field L] [Field M] (i : L →+* M) :
    ∃ f : M →+ L, f 1 = 1 ∧ ∀ s t, f (i s*t) = s * f t := by
  letI := i.toAlgebra
  obtain ⟨f,h⟩ := Module.Projective.exists_dual_eq_one L (one_ne_zero : (1 : M) ≠ 0)
  exact ⟨f.toAddMonoidHom,h,fun s t => f.map_smul s t⟩

theorem GenericStage.unramified (S : GenericStage F) (hx : IsNormal X.S) (Q : Prime S.Y) :
    ∃ P : Prime X, S.a.Index Q P 1 := by
  have := S.stalk Q.val
  have hdim := (asIso (S.a.f.stalkMap Q.val)).commRingCatIsoToRingEquiv.ringKrullDim
  rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight,Q.property] at hdim
  have hd : Order.coheight (S.a.f Q.val) = 1 := WithBot.coe_injective hdim
  obtain ⟨e,_,he⟩ := ramification_index hx S.normal (i := S.a.i) S.a.generic Q hd
  obtain ⟨u,hu,ho⟩ := prescribe S.normal Q 1
  obtain ⟨v,rfl⟩ := local_surjective S.a S.stalk u
  have hv := (map_ne_zero _).mp hu
  have h : e = 1 := by
    apply Nat.eq_one_of_dvd_one
    refine ⟨(Scheme.ord v (S.a.f Q.val)).natAbs,?_⟩
    simpa only [Int.natAbs_one,Int.natAbs_mul,Int.natAbs_natCast] using
      congrArg Int.natAbs (ho.symm.trans (he v hv))
  subst e
  exact ⟨⟨_,hd⟩,one_pos,rfl,he⟩

/-- Horizontal restriction preserves all coefficients, including those of
Weil divisors with no Cartier multiple. -/
theorem GenericStage.restrictWeil (S : GenericStage F) (hx : IsNormal X.S) :
    ∃ L : Divisor X →ₗ[ℝ] Divisor S.Y, ∀ D, S.a.Weil D (L D) := by
  choose P hP using S.unramified hx
  choose z hn hz using fun R => prescribe hx R 1
  have hfin (D : Divisor X) : (Function.support (fun Q => D (P Q))).Finite := by
    refine (D.support.finite_toSet.biUnion (fun R _ =>
      finiteOrderSupport (X := S.Y) (S.a.i (z R)))).subset ?_
    intro Q hQ
    refine Set.mem_iUnion₂.mpr ⟨P Q,Finsupp.mem_support_iff.mpr hQ,?_⟩
    change ord Q (S.a.i (z (P Q))) ≠ 0
    rw [(hP Q).2.2 _ (hn _),hz]
    simp
  refine ⟨{ toFun := fun D => Finsupp.ofSupportFinite (fun Q => D (P Q)) (hfin D)
            map_add' := by intro D E; ext Q; rfl
            map_smul' := by intro c D; ext Q; rfl },fun D Q => ?_⟩
  refine ⟨P Q,1,hP Q,?_⟩
  change D (P Q) = (1 : ℕ) * D (P Q)
  simp

theorem GenericStage.coefficients (S : GenericStage F) (hx : IsNormal X.S)
    {D : Divisor X} {J : Divisor S.Y} (h : S.a.Weil D J) (Q : Prime S.Y) :
    ∃ P, S.a.Index Q P 1 ∧ J Q = D P := by
  obtain ⟨P,hp⟩ := S.unramified hx Q
  obtain ⟨R,e,hr,he⟩ := h Q
  obtain ⟨rfl,rfl⟩ := hr.unique hp
  exact ⟨_,hp,by simpa using he⟩

/-- Localization with a sharp Cartier operator in place of the test
against global sections on every inverse image. -/
theorem GenericStage.localizeSharp [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (S : GenericStage F) (hx : IsNormal X.S) {K B : Divisor X}
    (hk : IsCanonical K) (hb : 0 ≤ B) (hbr : RationalDiv B) :
    ∃ J G : Divisor S.Y, IntegralDiv J ∧ S.a.Weil K J ∧
      0 ≤ G ∧ RationalDiv G ∧ S.a.Weil B G ∧
      ∃ θ : Operator p S.Y.F, Respects J θ ∧ Sharp J θ := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨L,hL⟩ := S.restrictWeil hx
  have hK := Duality.integral_of_canonical hk
  refine ⟨L K,L B,?_,hL K,?_,?_,hL B,?_⟩
  · intro Q
    obtain ⟨P,_,he⟩ := S.coefficients hx (hL K) Q
    rw [he]
    exact hK P
  · intro Q
    obtain ⟨P,_,he⟩ := S.coefficients hx (hL B) Q
    rw [he]
    exact hb P
  · intro Q
    obtain ⟨P,_,he⟩ := S.coefficients hx (hL B) Q
    rw [he]
    exact hbr P
  have hφ : ∃ φ : Operator p X.F, Respects K φ ∧ Sharp K φ := by
    by_cases h : Nonempty (Prime X)
    · exact standard hx h.some K hk
    letI := X.scalars
    have : CharP X.F p := charP_of_injective_ringHom (algebraMap k X.F).injective p
    obtain ⟨f,hf,hl⟩ := splitField (frobenius X.F p)
    exact ⟨⟨f,hl,1,hf⟩,fun P => (h ⟨P⟩).elim,fun P => (h ⟨P⟩).elim⟩
  obtain ⟨φ,hφ,hsharp⟩ := hφ
  obtain ⟨θ,hθ,hcomm⟩ := conjugate_local p S.a S.stalk φ
  refine ⟨θ,?_,?_⟩
  · intro Q t ht ht'
    obtain ⟨P,hP,he⟩ := S.coefficients hx (hL K) Q
    obtain ⟨u,rfl⟩ := local_surjective S.a S.stalk t
    have hu : u ≠ 0 := (map_ne_zero _).mp ht
    apply hθ Q u
    rw [hP.2.1]
    apply hφ P u hu
    simpa only [he,hP.2.2 u hu,Nat.cast_one,one_mul] using ht'
  · intro Q
    obtain ⟨P,hP,he⟩ := S.coefficients hx (hL K) Q
    obtain ⟨z,hz,hn,ho⟩ := hsharp P
    refine ⟨S.a.i z,by rw [hcomm,hz,map_one],(map_ne_zero _).mpr hn,?_⟩
    simpa only [he,hP.2.2 z hn,Nat.cast_one,one_mul] using ho

-- @supports TanI
-- @proof tani:localization | 8822 | research
/-- The restriction of an absolute canonical divisor to the ordinary generic
fibre has a Cartier operator with sharp height-one bounds. The horizontal
terms of an effective rational Weil boundary remain effective and rational. -/
theorem localizeCanonical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (F : Normalized π T) (S : GenericStage F) (K B : Divisor X)
    (hk : IsCanonical K) (hb : 0 ≤ B) (hbr : RationalDiv B) :
    ∃ J G : Divisor S.Y, IntegralDiv J ∧ S.a.Weil K J ∧
      0 ≤ G ∧ RationalDiv G ∧ S.a.Weil B G ∧
      ∃ θ : Operator p S.Y.F, Respects J θ ∧ Sharp J θ :=
  S.localizeSharp hp hx hk hb hbr

end BCHM.Generic
end
