module

public import BCHM.Types.Systems
import BCHM.Divisors
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsTwists
import BCHM.Session1.SystemsOrders
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-! Comparing horizontal prime divisors on two models that agree
over a dense open of the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked

variable {k : Type u} [Field k] {U V X Y Z T : Variety k}
    {f : X.S ⟶ Z.S} {g : Y.S ⟶ V.S} {i : U.S ⟶ X.S} {j : V.S ⟶ Z.S}
    {q : U.S ⟶ V.S} {a : Modification T U} {b : Modification T Y}

/-- Comparison by the closures of primes from a common open. -/
structure HorizontalMap (f : X.S ⟶ Z.S) (g : Y.S ⟶ V.S) where
  lift : {Q : Prime Y // Horizontal g Q} → Prime X
  preserves : ∀ Q, Horizontal f (lift Q)
  inj : Function.Injective lift
  covers : ∀ P, Horizontal f P → ∃ Q, lift Q = P

namespace HorizontalMap

theorem overOpen (F : X.S ⟶ Z.S) (O : Z.S.Opens)
    (hi : IsIso (F ∣_ O)) (x : X.S) (hx : F x ∈ O) :
    Order.coheight (F x) = Order.coheight x := by
  let z : (F ⁻¹ᵁ O).toScheme := ⟨x,hx⟩
  calc
    _ = Order.coheight ((F ∣_ O) z) := by
      rw [← morphismRestrict_base_coe F O z]
      exact coheight_eq_of_isOpenImmersion O.ι
    _ = Order.coheight z := coheight_eq_of_isOpenImmersion (F ∣_ O)
    _ = _ := (coheight_eq_of_isOpenImmersion (F ⁻¹ᵁ O).ι).symm

theorem overUnique (F : X.S ⟶ Z.S) (O : Z.S.Opens)
    (hi : IsIso (F ∣_ O)) (x y : X.S) (hx : F x ∈ O) (he : F x = F y) : x = y := by
  let z : (F ⁻¹ᵁ O).toScheme := ⟨x,hx⟩
  let w : (F ⁻¹ᵁ O).toScheme := ⟨y,show F y ∈ O from he ▸ hx⟩
  have hh : (F ∣_ O) z = (F ∣_ O) w := Subtype.ext
    ((morphismRestrict_base_coe F O z).trans (he.trans (morphismRestrict_base_coe F O w).symm))
  exact congrArg (fun t : (F ⁻¹ᵁ O).toScheme => t.val) ((F ∣_ O).homeomorph.injective hh)

private theorem overPoint (F : X.S ⟶ Z.S) (O : Z.S.Opens)
    (hi : IsIso (F ∣_ O)) (z : Z.S) (hz : z ∈ O) : ∃ x, F x = z := by
  let w : O.toScheme := ⟨z,hz⟩
  obtain ⟨x,hx⟩ := (F ∣_ O).homeomorph.surjective w
  exact ⟨x.val,(morphismRestrict_base_coe F O x).symm.trans
    (congrArg (fun t : O.toScheme => t.val) hx)⟩


set_option maxHeartbeats 750000 in
theorem fromSquare [IsOpenImmersion i] [IsOpenImmersion j]
    (hs : IsPullback i q f j) (he : a.f ≫ q = b.f ≫ g)
    {O : V.S.Opens} (ho : genericPoint V.S ∈ O)
    (ha : IsIso (a.f ∣_ (q ⁻¹ᵁ O))) (hb : IsIso (b.f ∣_ (g ⁻¹ᵁ O))) :
    ∃ H : HorizontalMap f g, ∀ Q, ∃ E : Prime T,
      i (a.f E.val) = (H.lift Q).val ∧ b.f E.val = Q.val.val := by
  have hy (x : T.S) : q (a.f x) = g (b.f x) :=
    congrArg (fun r : T.S ⟶ V.S => r x) he
  have hx (z : U.S) : f (i z) = j (q z) :=
    congrArg (fun r : U.S ⟶ Z.S => r z) hs.w
  have aux (Q : {Q : Prime Y // Horizontal g Q}) : ∃ (E : Prime T) (P : Prime X),
      i (a.f E.val) = P.val ∧ b.f E.val = Q.val.val ∧ Horizontal f P ∧
      a.f E.val ∈ q ⁻¹ᵁ O := by
    have hQ : Q.val.val ∈ g ⁻¹ᵁ O := by
      change g Q.val.val ∈ O
      rwa [show g Q.val.val = _ from Q.property]
    obtain ⟨x,hx'⟩ := overPoint _ _ hb _ hQ
    have hb' : b.f x ∈ g ⁻¹ᵁ O := hx'.symm ▸ hQ
    have hh : q (a.f x) = genericPoint V.S := by rw [hy,hx']; exact Q.property
    have ha' : a.f x ∈ q ⁻¹ᵁ O := show q (a.f x) ∈ O from hh.symm ▸ ho
    let E : Prime T := ⟨x,by rw [← overOpen _ _ hb _ hb',hx',Q.val.property]⟩
    let P : Prime X := ⟨i (a.f x),by
      rw [coheight_eq_of_isOpenImmersion i,overOpen _ _ ha _ ha']; exact E.property⟩
    refine ⟨E,P,rfl,hx',?_,ha'⟩
    change f (i (a.f x)) = _
    rw [hx,hh,genericPoint_eq_of_isOpenImmersion]
  choose E P hP hE hp hm using aux
  have heq (Q x) (h : i (a.f x) = (P Q).val) : (E Q).val = x := by
    apply overUnique _ _ ha _ _ (hm Q)
    exact i.isOpenEmbedding.injective ((hP Q).trans h.symm)
  refine ⟨⟨P,hp,?_,?_⟩,fun Q => ⟨E Q,hP Q,hE Q⟩⟩
  · intro Q R h
    have hh := heq Q (E R).val ((hP R).trans (congrArg Subtype.val h.symm))
    exact Subtype.ext (Subtype.ext ((hE Q).symm.trans ((congrArg b.f hh).trans (hE R))))
  intro A hA
  have hx' : A.val ∈ Set.range (pullback.fst f j) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨genericPoint V.S,(genericPoint_eq_of_isOpenImmersion j).trans hA.symm⟩
  obtain ⟨t,ht⟩ := hx'
  let z := hs.isoPullback.inv t
  have hZ : i z = A.val := by
    unfold z
    rw [← Scheme.Hom.comp_apply,hs.isoPullback_inv_fst,ht]
  have hq : q z = genericPoint V.S := by
    apply j.isOpenEmbedding.injective
    rw [← hx,hZ,genericPoint_eq_of_isOpenImmersion]
    exact hA
  have hz : z ∈ q ⁻¹ᵁ O := show q z ∈ O from hq.symm ▸ ho
  obtain ⟨x,hx'⟩ := overPoint _ _ ha _ hz
  have hx'' : a.f x ∈ q ⁻¹ᵁ O := hx'.symm ▸ hz
  have hG : g (b.f x) = genericPoint V.S := by rw [← hy,hx',hq]
  have hG' : b.f x ∈ g ⁻¹ᵁ O := show g (b.f x) ∈ O from hG.symm ▸ ho
  let Q : {Q : Prime Y // Horizontal g Q} := ⟨⟨b.f x,by
    rw [overOpen _ _ hb _ hG',← overOpen _ _ ha _ hx'',hx',
      ← coheight_eq_of_isOpenImmersion i,hZ,A.property]⟩,hG⟩
  have hQ : (E Q).val = x := by
    apply overUnique _ _ hb _ _ _ (hE Q)
    rw [hE Q]
    exact hG'
  exact ⟨Q,Subtype.ext ((hP Q).symm.trans (by rw [hQ,hx',hZ]))⟩


variable (H : HorizontalMap f g) {S : Prime Y} {B K : Divisor X}
    {J : Divisor Y} {m : ℕ} {R : Fin m → Divisor X} {I : Set ℚ}

def embedding (g : Y.S ⟶ V.S) : {Q : Prime Y // Horizontal g Q} ↪ Prime Y :=
  ⟨Subtype.val,Subtype.val_injective⟩

def strict (D : Divisor X) : Divisor Y :=
  (D.comapDomain H.lift H.inj.injOn).embDomain (embedding g)

theorem active (D : Divisor X) (Q : Prime Y) (h : Horizontal g Q) :
    H.strict D Q = D (H.lift ⟨Q,h⟩) := by
  unfold strict
  exact Finsupp.embDomain_apply_self (embedding g) _ ⟨Q,h⟩

theorem inactive (D : Divisor X) (Q : Prime Y) (h : ¬ Horizontal g Q) :
    H.strict D Q = 0 := by
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨A,rfl⟩
  exact h A.property

theorem nonneg (h : 0 ≤ B) : 0 ≤ H.strict B := by
  intro Q
  by_cases hQ : Horizontal g Q
  · rw [H.active B Q hQ]
    exact h _
  rw [H.inactive B Q hQ,Finsupp.zero_apply]

theorem rational (h : RationalDiv B) : RationalDiv (H.strict B) := by
  intro Q
  by_cases hQ : Horizontal g Q
  · rw [H.active B Q hQ]
    exact h _
  exact ⟨0,by rw [H.inactive B Q hQ,Rat.cast_zero]⟩

theorem row_strict (e : ℕ → ℕ → ℚ) (i : Fin m) :
    H.strict (B + row e i R) = H.strict B + row e i (H.strict ∘ R) := by
  ext Q
  by_cases hQ : Horizontal g Q
  · simp only [H.active _ Q hQ,Finsupp.add_apply,row,Finset.sum_apply',Function.comp_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by split <;> simp [Finsupp.smul_apply,H.active _ Q hQ]
  simp only [H.inactive _ Q hQ,Finsupp.add_apply,row,Finset.sum_apply',Function.comp_apply]
  simp [apply_ite (fun D : Divisor Y => D Q),Finsupp.smul_apply,H.inactive _ Q hQ]

theorem boundaryCoeffs (hs : ¬ Horizontal g S) (hi : 1 ∈ I) (hc : Coefficients B I) :
    Coefficients (S.divisor + H.strict B) I := by
  intro Q hQ
  by_cases he : S = Q
  · subst Q
    exact ⟨1,hi,by simp [Prime.divisor,H.inactive B S hs]⟩
  by_cases h : Horizontal g Q
  · simpa [Prime.divisor,he,H.active B Q h] using
      hc _ (show B (H.lift ⟨Q,h⟩) ≠ 0 from by
        simpa [Prime.divisor,he,H.active B Q h] using hQ)
  exact (hQ (by simp [Prime.divisor,he,H.inactive B Q h])).elim

theorem fractions (hs : ¬ Horizontal g S) (hk : IsCanonical K) (hj : IsCanonical J)
    (hf : Fractions B (-(K+B)) R) :
    Fractions (S.divisor + H.strict B) (-(J+(S.divisor+H.strict B))) (H.strict ∘ R) := by
  intro n z Q
  by_cases he : S = Q
  · subst Q
    exact (Int.fract_lt_one _).le.trans (by simp [Prime.divisor,H.inactive B S hs])
  obtain ⟨u,hu⟩ := integralCanonical hj Q
  by_cases hQ : Horizontal g Q
  · let P := H.lift ⟨Q,hQ⟩
    obtain ⟨v,hv⟩ := integralCanonical hk P
    have hS : (S.divisor + H.strict B) Q = B P := by simp [P,Prime.divisor,he,H.active _ Q hQ]
    have eq : (n • (-(J+(S.divisor+H.strict B))) + ∑ i, z i • (H.strict ∘ R) i) Q =
        (n • (-(K+B)) + ∑ i, z i • R i) P + ((n*(v-u) : ℤ) : ℝ) := by
      simp only [Finsupp.add_apply (n • _) _,Finsupp.smul_apply,zsmul_eq_mul,Finset.sum_apply',
        Function.comp_apply,H.active _ Q hQ,Finsupp.neg_apply,Int.cast_mul,Int.cast_sub]
      rw [Finsupp.add_apply,hS,hu,Finsupp.add_apply,hv]
      unfold P
      ring
    rw [eq,Int.fract_add_intCast,hS]
    exact hf n z P
  have hz : (n • (-(J+(S.divisor+H.strict B))) + ∑ i, z i • (H.strict ∘ R) i) Q =
      ((n*(-u) : ℤ) : ℝ) := by
    simp [Prime.divisor,he,Finsupp.smul_apply,zsmul_eq_mul,Finset.sum_apply',hu,H.inactive _ Q hQ]
  rw [hz,Int.fract_intCast]
  simp [Prime.divisor,he,H.inactive _ Q hQ]

end HorizontalMap
end BCHM.Bounded.Marked
end
