module

public import BCHM.Session1.BoundedPowers
public import BCHM.Session1.BoundedTrace
public import BCHM.Session1.BBTraceOperator
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The complement of any power monomial isolates its coefficient under the Cartier operator. -/
@[expose] public section
noncomputable section
open IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Powers

variable {R F : Type u} [CommRing R] [IsLocalRing R] [Field F] {b q : ℕ}

private theorem complement {w : Fin b → F} {T : F →+ F} (hT : Coordinate w q T)
    (hq : 0 < q) (i j : Fin b → Fin q) :
    T (monomial w (fun l => q-1-(i l).val) * monomial w (fun l => (j l).val)) =
      if i = j then 1 else 0 := by
  let a := fun l => q-1-(i l).val + (j l).val
  have he : monomial w (fun l => q-1-(i l).val) * monomial w (fun l => (j l).val) =
      monomial w a := by simp only [a,monomial,pow_add,Finset.prod_mul_distrib]
  rw [he]
  split
  · rename_i h
    have ha (l) : a l = q-1 := by unfold a; rw [h]; omega
    rw [hT.2 a (fun l => by rw [ha]; omega),if_pos ha]
  · rename_i h
    let m := fun l => a l / q
    let n := fun l => a l % q
    have hn (l) : n l < q := Nat.mod_lt _ hq
    have hmn : a = fun l => m l * q + n l := funext fun l => (Nat.div_add_mod' _ _).symm
    have hne : ¬∀ l, n l = q-1 := by
      intro ht
      apply h
      funext l
      apply Fin.ext
      have hm : m l = 0 := by
        by_contra! hm
        have hle : q ≤ m l * q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hm)
        have h' := congrFun hmn l
        rw [ht] at h'
        unfold a at h'
        omega
      have h' := congrFun hmn l
      rw [ht,hm,zero_mul,zero_add] at h'
      unfold a at h'
      omega
    rw [congrArg (monomial w) hmn,monomial_split,hT.1,hT.2 n hn,if_neg hne,mul_zero]

theorem dual (ι : R →+* F) (w : Fin b → R) {T : F →+ F}
    (hT : Coordinate (fun i => ι (w i)) q T) (hq : 0 < q)
    (hw : ∀ x : R, ∃ r : (Fin b → Fin q) → R,
      x = ∑ i, r i ^ q * ∏ l, w l ^ (i l).val)
    (x : R) (hx : x ∉ Ideal.span {a : R | ∃ y ∈ maximalIdeal R, a = y^q}) :
    ∃ y : R, T (ι (y*x)) = 1 := by
  obtain ⟨r,hr⟩ := hw x
  obtain ⟨i,hi⟩ : ∃ i, IsUnit (r i) := by
    by_contra! h
    apply hx
    rw [hr]
    refine Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ ?_)
    exact Ideal.subset_span ⟨r i,by simpa [mem_maximalIdeal] using h i,rfl⟩
  let z := monomial w (fun l => q-1-(i l).val)
  have he : T (ι (z*x)) = ι (r i) := by
    rw [hr,Finset.mul_sum,map_sum,map_sum,Finset.sum_eq_single i]
    · rw [mul_left_comm,map_mul,map_pow,hT.1,map_mul]
      have hh := complement hT hq i i
      simp only [z,monomial,map_prod,map_pow] at hh ⊢
      rw [hh,if_true,mul_one]
    · intro j _ h
      rw [mul_left_comm,map_mul,map_pow,hT.1,map_mul]
      have hh := complement hT hq i j
      simp only [z,monomial,map_prod,map_pow] at hh ⊢
      rw [hh,if_neg (Ne.symm h),mul_zero]
    · simp
  obtain ⟨c,hc⟩ := hi.exists_left_inv
  refine ⟨c^q*z,?_⟩
  rw [mul_assoc,map_mul,map_pow,hT.1,he,← map_mul,hc,map_one]

end BCHM.Bounded.Powers
end
end

/-! The rational trace acts perfectly in every regular local ring.
Perfectness is independent of the unit in a local equation. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.Operator
open Comparison
variable {k : Type u} [Field k] {X : Variety k} {p n q : ℕ}
attribute [local instance] Variety.scalars

theorem extraction (K : Frame X n) (T : X.F →+ X.F) (hT : BB.Extracts K q T)
    (hq : 0 < q) (z : Fin n → X.F) (a : X.F) (ha : K.ω = a • wedge X z) :
    Powers.Coordinate z q (T.comp (AddMonoidHom.mulLeft (a^(q-1)))) := by
  have ha0 : a ≠ 0 := fun h => K.nz (by rw [ha,h,zero_smul])
  constructor
  · intro x y
    change T (a^(q-1)*(x^q*y)) = x*T (a^(q-1)*y)
    rw [mul_left_comm,hT.1]
  intro r hr
  let i := fun j => (⟨r j,hr j⟩ : Fin q)
  let j : Fin q := ⟨q-1,by omega⟩
  let b : (Fin n → Fin q) → X.F := fun l => if l = i then a else 0
  have he : a*(a^(q-1)*monomial z r) = ∑ l, b l ^ q * ∏ h, z h ^ (l h).val := by
    rw [Finset.sum_eq_single i]
    · rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hq]
      simp [monomial,b,i]
    · intro l _ hl
      simp [b,hl,zero_pow hq.ne']
    · simp
  change T (a^(q-1)*monomial z r) = _
  apply mul_left_cancel₀ ha0
  rw [hT.2 z a ha _ b j (show j.val+1 = q by unfold j; simp [Nat.sub_add_cancel hq]) he]
  have hij : (fun _ => j) = i ↔ ∀ s, r s = q - 1 :=
    ⟨fun h s => congrArg Fin.val (congrFun h.symm s),
     fun h => funext fun s => Fin.ext (h s).symm⟩
  simp [b,hij,mul_ite]

variable [IsAlgClosed k] [LocallyOfFiniteType X.toSpec] [CharP k p]

theorem closed_regular (y : X.S) (hy : IsRegularLocalRing (X.S.presheaf.stalk y)) :
    ∃ x : X.S, y ⤳ x ∧ IsRegularLocalRing (X.S.presheaf.stalk x) ∧ IsClosed ({x} : Set X.S) := by
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have hreg := (Scheme.isJ2_of_locallyOfFiniteType_over_field k X.toSpec).isOpen_regularLocus (𝟙 X.S)
  obtain ⟨x,⟨hspec,hxreg⟩,hcl⟩ := nonempty_inter_closedPoints
    (Z := closure {y} ∩ AlgebraicGeometry.regularLocus X.S)
    ⟨y,subset_closure rfl,hy⟩ (isClosed_closure.isLocallyClosed.inter hreg.isLocallyClosed)
  exact ⟨x,specializes_iff_mem_closure.mpr hspec,hxreg,hcl⟩

theorem pairing (hx : IsNormal X.S) (hp : p.Prime) (K : Frame X n) (e : ℕ) (he : 0 < e)
    (T : X.F →+ X.F) (ht : BB.Extracts K (p^e) T)
    (y : X.S) (hy : IsRegularLocalRing (X.S.presheaf.stalk y))
    (f : X.F) (hf : LocalEquation K.K y f) :
    let R := X.S.presheaf.stalk y
    let ι := algebraMap R X.S.functionField
    (∀ r : R, T (f^(p^e-1)*ι r) ∈ Set.range ι) ∧
    (∀ u : R, u ∉ Ideal.span {z : R | ∃ y ∈ maximalIdeal R, z = y^(p^e)} →
      ∃ v : R, T (f^(p^e-1)*ι (v*u)) = 1) := by
  obtain ⟨x,hxy,hx',hc⟩ := closed_regular y hy
  obtain ⟨a,w,hw,ha,U,hU,h₀,h₁⟩ := BB.chartAtRegular hx hp K e he x hx' hc
  have hq := pow_pos hp.pos e
  obtain ⟨v,hv,hv'⟩ := BB.localizedCoordinates hq hw hxy
  rw [← hv'] at ha
  have ha' : LocalEquation K.K y a := ⟨U,hxy.mem_open U.isOpen hU,h₀,h₁⟩
  let R := X.S.presheaf.stalk y
  let ι := algebraMap R X.S.functionField
  let q := p^e
  have hf' : f ≠ 0 := by obtain ⟨_,_,h,_⟩ := hf; exact h
  constructor
  · intro r
    obtain ⟨u,_,hu⟩ := Session1.ratio_unit hx hf ha'
    have h := (ht.onStalk K hq y v hv a ha).1 (u^(q-1)*r)
    change ι u = _ at hu
    change T (a^(q-1)*ι (u^(q-1)*r)) ∈ Set.range ι at h
    rw [map_mul ι,map_pow ι,hu,← mul_assoc,← mul_pow,mul_div_cancel₀ _ h₀] at h
    exact h
  · intro r hr
    obtain ⟨u,_,hu⟩ := Session1.ratio_unit hx ha' hf
    obtain ⟨b,hb⟩ := Powers.dual ι v (extraction K T ht hq _ a ha) hq hv r hr
    refine ⟨u^(q-1)*b,?_⟩
    change T (f^(q-1) * ι ((u^(q-1)*b)*r)) = _
    change ι u = _ at hu
    rw [mul_assoc,map_mul ι,map_pow ι,hu,← mul_assoc,← mul_pow,mul_div_cancel₀ _ hf']
    exact hb

end BCHM.Bounded.Operator
end
end
