module

public import BCHM.Session2.ResolutionFanMonomial
public import BCHM.Session2.ResolutionFanIdeal
public import BCHM.Session2.ResolutionFanDimension
public import BCHM.Session2.ResolutionFanFibres
import BCHM.Session3.Frames
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! The projective fan model and its local characterization. Cartier
multiples suffice everywhere. Wherever both axes are separately
Cartier, the same initiality gives charts in their primitive
equations. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m : ℕ}

def IdealSystem (F : Fan m) (I J : X.S.IdealSheafData) : X.S.IdealSheafData :=
  ∏ i, (I^(F.v i).2 ⊔ J^(F.v i).1)

theorem stalk_prod {ι : Type*} (s : Finset ι) (I : ι → X.S.IdealSheafData) (x : X.S) :
    IdealSheafData.stalk (∏ i ∈ s, I i) x = ∏ i ∈ s, IdealSheafData.stalk (I i) x := by
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let U : X.S.affineOpens := ⟨V,hV⟩
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty,IdealSheafData.stalk_eq_map_germ _ x U hx]
    rw [show (1 : X.S.IdealSheafData) = ⊤ from rfl,Scheme.IdealSheafData.ideal_top,Pi.top_apply,
      Ideal.map_top,Ideal.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,← ih,
      IdealSheafData.stalk_eq_map_germ _ x U hx,
      IdealSheafData.stalk_eq_map_germ (I a) x U hx,
      IdealSheafData.stalk_eq_map_germ _ x U hx,Scheme.IdealSheafData.ideal_mul,Pi.mul_apply,
      Ideal.map_mul]

theorem stalk_binomial {I J : X.S.IdealSheafData} {x : X.S}
    (s t : X.S.presheaf.stalk x) (n : ℕ)
    (hs : IdealSheafData.stalk I x = Ideal.span {s^n})
    (ht : IdealSheafData.stalk J x = Ideal.span {t^n}) (v : Ray) :
    IdealSheafData.stalk (I^v.2 ⊔ J^v.1) x = binomial s t n v := by
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let U : X.S.affineOpens := ⟨V,hV⟩
  rw [IdealSheafData.stalk_eq_map_germ _ x U hx,Scheme.IdealSheafData.ideal_sup,Pi.sup_apply,
    Scheme.IdealSheafData.ideal_pow,Scheme.IdealSheafData.ideal_pow,Pi.pow_apply,Pi.pow_apply,
    Ideal.map_sup,Ideal.map_pow,Ideal.map_pow,← IdealSheafData.stalk_eq_map_germ I,
    ← IdealSheafData.stalk_eq_map_germ J,hs,ht,Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    ← Ideal.span_union,Set.singleton_union,← pow_mul,← pow_mul,Nat.mul_comm n v.2,Nat.mul_comm n v.1,
    pow_mul,pow_mul]
  rfl

theorem stalk_total (F : Fan m) {I J : X.S.IdealSheafData} {x : X.S}
    (s t : X.S.presheaf.stalk x) (n : ℕ)
    (hs : IdealSheafData.stalk I x = Ideal.span {s^n})
    (ht : IdealSheafData.stalk J x = Ideal.span {t^n}) :
    IdealSheafData.stalk (IdealSystem F I J) x = total F s t n := by
  rw [IdealSystem,stalk_prod,total]
  exact Finset.prod_congr rfl fun i _ => stalk_binomial s t n hs ht (F.v i)

theorem Represents.stalk {I : X.S.IdealSheafData} {D : Divisor X}
    (h : Represents I D) {x : X.S} {s : X.S.presheaf.stalk x}
    (hs : LocalEquation D x (algebraMap _ X.S.functionField s)) :
    IdealSheafData.stalk I x = Ideal.span {s} := by
  obtain ⟨t,ht,he⟩ := h x _ hs
  rwa [IsFractionRing.injective _ X.S.functionField ht] at he

theorem away (P : Prime X) {x : X.S} (h : x ∉ P.locus) (n : ℕ) :
    LocalEquation (n • P.divisor) x 1 := by
  refine ⟨⟨P.locusᶜ,isClosed_closure.isOpen_compl⟩,h,one_ne_zero,fun Q hQ => ?_⟩
  have hne : P ≠ Q := by
    intro he
    subst Q
    exact hQ (subset_closure (Set.mem_singleton _))
  simp [Prime.divisor,hne,ord]

def Charts (D : TwoFloors X W) (F : Fan m) (a : Modification Y X) (N : ℕ) : Prop :=
  ∀ (y : Y.S) (s t : X.S.presheaf.stalk (a.f y)) (n : ℕ),
    LocalEquation (N • D.S.divisor) (a.f y) (algebraMap _ X.S.functionField (s^n)) →
    LocalEquation (N • D.A.divisor) (a.f y) (algebraMap _ X.S.functionField (t^n)) →
    Initial (a.f.stalkMap y).hom (total F s t n)

theorem projectiveModel (D : TwoFloors X W) (F : Fan m) (N : ℕ) :
    ∃ (Y : Variety k) (a : Modification Y X), IsNormal Y.S ∧ Charts D F a N := by
  obtain ⟨I,hI⟩ := supported D.dlt.1.2.1.1 D.S N
  obtain ⟨J,hJ⟩ := supported D.dlt.1.2.1.1 D.A N
  have hn : IdealSystem F I J ≠ ⊥ := by
    let x := genericPoint X.S
    have hx (P : Prime X) : x ∉ P.locus := by
      intro h
      have h' : x = P.val := ((genericPoint_specializes P.val).antisymm
        (specializes_iff_mem_closure.mpr h)).eq
      have h0 := P.property
      rw [← h',show Order.coheight x = 0 from Order.coheight_top _] at h0
      exact zero_ne_one h0
    have hs := stalk_total F (1 : X.S.presheaf.stalk x) 1 1
      (hI.stalk (by rw [one_pow,map_one];exact away D.S (hx D.S) _))
      (hJ.stalk (by rw [one_pow,map_one];exact away D.A (hx D.A) _))
    intro e
    obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    rw [e,IdealSheafData.stalk_eq_map_germ _ x ⟨V,hV⟩ hx,Scheme.IdealSheafData.ideal_bot,
      Pi.bot_apply,Ideal.map_bot] at hs
    have he : total F (1 : X.S.presheaf.stalk x) 1 1 = ⊤ := by simp [total,binomial]
    exact bot_ne_top (hs.trans he)
  obtain ⟨Y,a,hy,ha⟩ := universal _ hn
  refine ⟨Y,a,hy,fun y s t n hs ht => ?_⟩
  rw [← stalk_total F s t n (hI.stalk hs) (hJ.stalk ht)]
  exact initial a hy _ ha y

end BCHM.Comparison.FanBlowup
end
end

