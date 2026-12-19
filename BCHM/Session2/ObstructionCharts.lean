module
public import BCHM.Session2.Kernels
public import BCHM.Session2.AdjunctionAffine
import BCHM.Session1.ChartClearing
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Sections on the large open. Each cocycle is a coboundary after
multiplication by a function not vanishing at any one prescribed point
of the cover. The same basic open calculation gives global test sections
for divisibility at the height one points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Obstruction
open Session1
variable {k : Type u} [Field k] {X : Variety k} {r : ℕ}
  {D : Divisor X} {U : BigOpen X r} {z : Fin r → Fin r → X.F}

abbrev val (X : Variety k) : Γ(X.S,⊤) →+* X.F := (X.S.germToFunctionField ⊤).hom

theorem atPoint (a : Γ(X.S,⊤)) (x : X.S) : Reg x (val X a) :=
  ⟨_,X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) a⟩

theorem regular (a : Γ(X.S,⊤)) (x : X.S) : Local 0 x (val X a) := by
  obtain ⟨t,ht⟩ := atPoint a x
  rw [← ht]
  exact .inr fun P hp => by
    rw [Finsupp.zero_apply,add_zero]
    exact (Modification.identity X).pull_germ_nonneg P hp t

theorem ofLocal {x : X.S} {f : X.F} (hf : Local D x f) (a : Γ(X.S,⊤)) :
    Local D x (val X a * f) := by simpa using localMul (regular a x) hf

theorem boundary (hn : IsNormal X.S) (q : Γ(X.S,⊤)) (x : X.S)
    (hx : x ∈ X.S.basicOpen q) :
    val X q ≠ 0 ∧ (∀ P : Prime X, P.val ∈ X.S.basicOpen q → ord P (val X q) = 0) ∧
      ∀ P : Prime X, P.val ∉ X.S.basicOpen q → 0 < ord P (val X q) := by
  have h (y : X.S) : algebraMap (X.S.presheaf.stalk y) X.S.functionField
      (X.S.presheaf.germ ⊤ y trivial q) = val X q :=
    X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top y) q
  have hq : val X q ≠ 0 := by
    rw [← h x]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen q x trivial).mp hx).ne_zero
  refine ⟨hq,fun P hp => ?_,fun P hp => ?_⟩
  · rw [ord,← h P.val]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen q P.val trivial).mp hp)
  have := primeDVR hn P
  rw [← h P.val] at hq ⊢
  have hg : X.S.presheaf.germ ⊤ P.val trivial q ≠ 0 := fun he => hq (by rw [he,map_zero])
  exact (Scheme.mem_maximalIdeal_iff_one_le_ord hg).mp
    (fun hu => hp ((X.S.mem_basicOpen q P.val trivial).mpr hu))

theorem testAt (hn : IsNormal X.S) [IsAffine X.S] (hd : IntegralDiv D) (P : Prime X) :
    ∃ f ∈ Sections (-D), f ≠ 0 ∧ (ord P f : ℝ) = D P := by
  obtain ⟨a,ha⟩ := hd P
  have := primeDVR hn P
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let f := algebraMap (X.S.presheaf.stalk P.val) X.S.functionField t ^ a
  have hf : f ≠ 0 := zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero ht.ne_zero)
  have ho : D P = (ord P f : ℝ) := by
    unfold f ord
    rw [ha,Scheme.ord_zpow_algebraMap_irreducible ht]
  obtain ⟨V,hv,_,he⟩ := eqn_at_prime hf ho
  obtain ⟨q,hq,hpq⟩ := (isAffineOpen_top X.S).exists_basicOpen_le (V := V) ⟨P.val,hv⟩ trivial
  obtain ⟨hg,hz,hp⟩ := boundary hn q P.val hpq
  obtain ⟨n,h⟩ := clear_poles (V := X.S.basicOpen q) (W := ⊤) (-D) 0 f (val X q) hf hg
    (fun Q hQ => by simp [he Q (hq hQ)]) (fun Q hQ => by simp [hz Q hQ])
    (fun Q _ hQ => by simpa using hp Q hQ)
  refine ⟨_,fun x => .inr fun Q _ => ?_,mul_ne_zero hf (pow_ne_zero n hg),?_⟩
  · simpa only [smul_zero,add_zero] using h Q trivial
  · unfold ord at *
    rw [Scheme.ord_mul hf (pow_ne_zero n hg),Scheme.ord_pow,hz P hpq,mul_zero,add_zero,ho]

theorem testSome (hn : IsNormal X.S) [IsAffine X.S] (D : Divisor X) :
    ∃ f ∈ Sections (-D), f ≠ 0 := by
  have hclosed : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  let W : X.S.Opens := ⟨(support D)ᶜ,hclosed.isOpen_compl⟩
  have hg : genericPoint X.S ∈ W := by
    intro h
    obtain ⟨P,_,hp⟩ := Set.mem_iUnion₂.mp h
    have e : P.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hp).antisymm (genericPoint_specializes _)).eq
    have hmax : IsMax P.val := by
      rw [e]
      exact fun y _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
    exact one_ne_zero (P.property.symm.trans (Order.coheight_eq_zero.mpr hmax))
  obtain ⟨q,hq,hpq⟩ := (isAffineOpen_top X.S).exists_basicOpen_le (V := W)
    ⟨_,hg⟩ trivial
  obtain ⟨hq0,hz,hp⟩ := boundary hn q _ hpq
  obtain ⟨m,hm⟩ := clear_poles (V := X.S.basicOpen q) (W := ⊤) (-D) 0 1 _ one_ne_zero hq0
    (fun P hP => by
      have h : D P = 0 := by_contra fun h => hq hP
        (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr h,subset_closure (Set.mem_singleton _)⟩)
      simp [ord,h])
    (fun P hP => by simp [hz P hP]) (fun P _ hP => by simpa using hp P hP)
  exact ⟨_,fun x => .inr fun Q _ => by simpa using hm Q trivial,pow_ne_zero m hq0⟩

theorem extendAt (hn : IsNormal X.S) (q : Γ(X.S,⊤)) (x : X.S)
    (hx : x ∈ X.S.basicOpen q) (V : X.S.Opens) (f : X.F)
    (hf : ∀ y ∈ V, y ∈ X.S.basicOpen q → Local D y f) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ V, Local D y (val X (q^n)*f) := by
  by_cases h0 : f = 0
  · exact ⟨0,fun _ _ _ _ => .inl (by rw [h0,mul_zero])⟩
  obtain ⟨hg,hz,hp⟩ := boundary hn q x hx
  obtain ⟨m,hm⟩ := clear_poles (V := V ⊓ X.S.basicOpen q) (W := V) D 0 f (val X q) h0 hg
    (fun P hP => (hf _ hP.1 hP.2).resolve_left h0 P (specializes_refl _))
    (fun P hP => by simp [hz P hP.2])
    (fun P hP hP' => by simpa using hp P (fun h => hP' ⟨hP,h⟩))
  refine ⟨m,fun n hmn y hy => ?_⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h : Local D y (f * val X q ^ m) := .inr fun P hP => by
    simpa using hm P (hP.mem_open V.isOpen hy)
  rw [pow_add,mul_comm (q^m),map_mul,mul_assoc,map_pow (val X) q m,mul_comm _ f]
  exact ofLocal h (q^a)

/-- The annihilator of the class in the affine coordinate ring. -/
def annihilator (hn : IsNormal X.S) (U : BigOpen X r) (D : Divisor X)
    (z : Fin r → Fin r → X.F) : Ideal Γ(X.S,⊤) where
  carrier := {a | Coboundary U D (fun i j => val X a * z i j)}
  zero_mem' := ⟨fun _ => 0,fun _ _ _ => .inl rfl,by simp⟩
  add_mem' := by
    intro a b ha hb
    change Coboundary _ _ _ at ha hb
    simp only [Set.mem_setOf_eq,map_add,add_mul]
    exact cobAdd hn ha hb
  smul_mem' := by
    intro a b hb
    change Coboundary _ _ _ at hb
    simp only [Set.mem_setOf_eq,smul_eq_mul,map_mul,mul_assoc]
    exact cobMul a hb

theorem avoidPrime (hn : IsNormal X.S) [IsAffine X.S] (hz : Cocycle U D z)
    (P : Ideal Γ(X.S,⊤)) (hP : P.IsPrime) (hc : P.height < 3) :
    ¬ annihilator hn U D z ≤ P := by
  have ha := isAffineOpen_top X.S
  obtain ⟨x,he⟩ := ha.isoSpec.hom.surjective (⟨P,hP⟩ : PrimeSpectrum Γ(X.S,⊤))
  have hj : (ha.primeIdealOf ⟨x.val,x.property⟩).asIdeal = P := congrArg PrimeSpectrum.asIdeal he
  have hh : Order.coheight x.val < 3 := by
    rw [← Adjunction.affineHeight ha _ x.property,hj]
    exact hc
  obtain ⟨i,hi⟩ := U.large x.val hh
  obtain ⟨q,hq,hx⟩ := ha.exists_basicOpen_le (V := (U.V i).1) ⟨x.val,hi⟩ x.property
  have hq' : q ∉ P := by
    rw [← hj]
    exact (ha.mem_basicOpen_iff_notMem_primeIdealOf _ _).mp hx
  choose N hN using fun j => extendAt hn q x.val hx (U.V j).1 (z i j)
    (D := D) (fun y hy h => hz.1 i j y (hq h) hy)
  let n := Finset.univ.sup N
  have hm : q^n ∈ annihilator hn U D z := by
    refine ⟨fun j => val X (q^n) * z i j,fun j => hN j _ (Finset.le_sup (Finset.mem_univ j)),
      fun j l => ?_⟩
    rw [← mul_sub,← hz.2 i j l,add_sub_cancel_left]
  exact fun h => hq' (hP.mem_of_pow_mem n (h hm))

theorem height (S : Type u) [CommRing S] [Algebra S Γ(X.S,⊤)]
    [Module.Finite S Γ(X.S,⊤)] (hn : IsNormal X.S) [IsAffine X.S] (hz : Cocycle U D z)
    (P : PrimeSpectrum S) (hP : (annihilator hn U D z).under S ≤ P.asIdeal) :
    3 ≤ P.asIdeal.height := by
  obtain ⟨Q,hQ,hQ',hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ (annihilator hn U D z) hP
  have hQ'' : 3 ≤ Q.height := le_of_not_gt fun h => avoidPrime hn hz Q hQ' h hQ
  let H := PrimeSpectrum.comap (algebraMap S Γ(X.S,⊤))
  have hm : StrictMono H := by
    intro A' B' h
    exact Ideal.IsIntegral.under_lt_under (R := S) (I := A'.asIdeal) (J := B'.asIdeal) h
  have e : H ⟨Q,hQ'⟩ = P := PrimeSpectrum.ext hq
  rw [← e,PrimeSpectrum.height_eq_orderHeight]
  rw [← show (⟨Q,hQ'⟩ : PrimeSpectrum Γ(X.S,⊤)).asIdeal = Q from rfl,
    PrimeSpectrum.height_eq_orderHeight] at hQ''
  exact hQ''.trans (Order.height_le_height_apply_of_strictMono H hm ⟨Q,hQ'⟩)

end BCHM.Comparison.Obstruction
end
