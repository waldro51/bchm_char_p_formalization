module

public import BCHM.Session1.BBTraceOperator
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Tracing global sections and changing the source trivialization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BB
open Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
  [LocallyOfFiniteType X.toSpec] {p n : ℕ} [CharP k p]

private theorem rationalSection (hx : IsNormal X.S) (hp : p.Prime)
    (K : Frame X n) (e : ℕ) (he : 0 < e) (T : X.F →+ X.F) (ht : Extracts K (p^e) T)
    (C D : Divisor X) (hc : Cartier C)
    (hd : ∀ P, D P ≤ ↑(p^e : ℕ)*C P - ↑(p^e-1 : ℕ)*K.K P)
    (s : X.F) (hs : IsSection D ⊤ 1 s) : IsSection C ⊤ 1 (T s) := by
  by_cases hz : T s = 0
  · exact Or.inl hz
  have hs0 : s ≠ 0 := fun h => hz (by rw [h,map_zero])
  have hq := pow_pos hp.pos e
  apply (unroundedSectionTest _ _ _ _ hz).mpr
  intro P _
  have := primeStalkDVR hx P
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have hreg := (Scheme.isJ2_of_locallyOfFiniteType_over_field k X.toSpec).isOpen_regularLocus (𝟙 X.S)
  obtain ⟨x,⟨hspec,hxreg⟩,hcl⟩ := nonempty_inter_closedPoints
    (Z := closure {P.val} ∩ AlgebraicGeometry.regularLocus X.S)
    ⟨P.val,subset_closure rfl,show IsRegularLocalRing (X.S.presheaf.stalk P.val) from inferInstance⟩
    (isClosed_closure.isLocallyClosed.inter hreg.isLocallyClosed)
  have hpx : P.val ⤳ x := specializes_iff_mem_closure.mpr hspec
  obtain ⟨a,w,hw,ha,U,hU,ha0,hK⟩ := chartAtRegular hx hp K e he x hxreg hcl
  obtain ⟨v,hv,hv'⟩ := localizedCoordinates hq hw hpx
  rw [← hv'] at ha
  obtain ⟨V,g,hV,hg,hC⟩ := hc P.val
  have hpos : 0 ≤ Scheme.ord (g^(p^e)*s/a^(p^e-1)) P.val := by
    have h := (unroundedSectionTest D ⊤ 1 s hs0).mp hs P trivial
    rw [Nat.cast_one,one_mul] at h
    have hf := hd P
    rw [hC P hV,hK P (hpx.mem_open U.isOpen hU)] at hf
    unfold ord at h hf
    rw [Scheme.ord_div _ (mul_ne_zero (pow_ne_zero _ hg) hs0) (pow_ne_zero _ ha0),
      Scheme.ord_mul (pow_ne_zero _ hg) hs0,Scheme.ord_pow,Scheme.ord_pow]
    exact_mod_cast (show (0 : ℝ) ≤ ↑(p^e : ℕ)*(Scheme.ord g P.val : ℝ) + Scheme.ord s P.val -
      ↑(p^e-1 : ℕ)*Scheme.ord a P.val by linarith)
  obtain ⟨b,hb⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr hpos
  obtain ⟨c,hc'⟩ := (ht.onStalk K hq P.val v hv a ha).1 b
  rw [hb,mul_div_cancel₀ _ (pow_ne_zero _ ha0),ht.1] at hc'
  have hne : c ≠ 0 := fun h => mul_ne_zero hg hz (by rw [← hc',h,map_zero])
  have h := Scheme.ord_algebraMap_nonneg (X := X.S) (x := P.val) hne
  rw [hc',Scheme.ord_mul hg hz,add_comm] at h
  rw [Nat.cast_one,one_mul,hC P hV,ord,ord]
  exact_mod_cast h

theorem traceLocal (hx : IsNormal X.S) (hp : p.Prime)
    (K : Frame X n) (C D : Divisor X) (hc : Cartier C)
    (x : X.S) (hs : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hcl : IsClosed ({x} : Set X.S)) (e : ℕ) (he : 0 < e)
    (hd : ∀ P, D P ≤ ↑(p^e : ℕ)*C P - ↑(p^e-1 : ℕ)*K.K P)
    (hd' : ∀ P : Prime X, P.val ⤳ x → D P = ↑(p^e : ℕ)*C P - ↑(p^e-1 : ℕ)*K.K P) :
    let R := X.S.presheaf.stalk x
    let ι := algebraMap R X.S.functionField
    ∀ f, LocalEquation D x f →
      ∃ (g : X.F) (T : R →+ R), LocalEquation C x g ∧
        (∀ a z, T (a^(p^e)*z) = a*T z) ∧ (∃ v, T v = 1) ∧
        ∀ s, IsSection D ⊤ 1 s → ∀ a, ι a = f*s →
          ∃ u, IsSection C ⊤ 1 u ∧ ι (T a) = g*u := by
  let R := X.S.presheaf.stalk x
  let ι := algebraMap R X.S.functionField
  have hi : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
  let q := p^e
  have hq := pow_pos hp.pos e
  dsimp only
  intro f hf
  obtain ⟨T,hT⟩ := rationalOperator hp K e he x hs hcl
  obtain ⟨a,w,hw,ha,U,hU,ha0,hK⟩ := chartAtRegular hx hp K e he x hs hcl
  obtain ⟨V,g,hV,hg,hC⟩ := hc x
  have hD : LocalEquation D x (g^q/a^(q-1)) := by
    apply equationOfOrder _ _ _ (div_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ ha0))
    intro P hpx
    rw [hd' P hpx,hC P (hpx.mem_open V.isOpen hV),hK P (hpx.mem_open U.isOpen hU)]
    simp only [ord,Scheme.ord_div _ (pow_ne_zero _ hg) (pow_ne_zero _ ha0),
      Scheme.ord_pow,Int.cast_sub,Int.cast_mul,Int.cast_natCast,q]
  obtain ⟨u,hu,hu'⟩ := Session1.ratio_unit hx hD hf
  obtain ⟨hloc,v,hv⟩ := hT.onStalk K hq x w hw a ha
  choose L hL using fun z : R => hloc (u*z)
  let L' : R →+ R := {
    toFun := L
    map_zero' := hi (by rw [hL,mul_zero,map_zero,mul_zero,map_zero])
    map_add' := fun z t => hi (by
      rw [map_add,hL,hL,hL,mul_add,map_add,mul_add,map_add]) }
  refine ⟨g,L',⟨V,hV,hg,hC⟩,?_,?_,?_⟩
  · intro b z
    change L (b^q*z) = b*L z
    apply hi
    rw [map_mul,hL,hL,mul_left_comm u (b^q),map_mul (algebraMap _ X.S.functionField),
      map_pow (algebraMap _ X.S.functionField),mul_left_comm,hT.1]
  · obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp hu
    refine ⟨r*v,?_⟩
    change L (r*v) = 1
    apply hi
    rw [hL,← mul_assoc,hr,one_mul,hv,map_one]
  · intro s hsec b hb
    refine ⟨T s,rationalSection hx hp K e he T hT C D hc hd s hsec,?_⟩
    change ι (L b) = g*T s
    obtain ⟨_,_,hf0,_⟩ := hf
    rw [hL,map_mul (algebraMap _ X.S.functionField),hu',hb,← hT.1]
    congr 1
    field_simp
    unfold q
    ring

end BCHM.BB
