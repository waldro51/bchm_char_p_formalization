module

public import BCHM.Session2.ResolutionPencilKernel
import BCHM.Session2.FiniteCover
import BCHM.Session2.LatticeClear
import BCHM.Session1.Restriction
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Abel

/-! Detect a disagreement of two markings over the graph using a test
whose inverse is regular downstairs and has a pole upstairs. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilRoots
variable {k : Type u} [Field k] {X Y Z : Variety k} {N : Divisor Y}

private theorem noInverse {L : Type u} [Field L] {U : X.S.Opens} [Nonempty U]
    (hu : IsAffineOpen U) (A : Subring X.F) (ρ : A →+* L)
    (ha : ∀ r, X.S.germToFunctionField U r ∈ A)
    {x : X.S} (hx : x ∈ U) (h : ∀ (t : A) (r : X.S.presheaf.stalk x),
      algebraMap _ X.S.functionField r = (t : X.F) → (IsUnit r ↔ ρ t ≠ 0))
    (t : A) (ht : ρ t = 0) (ht' : (t : X.F) ≠ 0) : ¬ Reg x (t : X.F)⁻¹ := by
  intro hr
  let j := (X.S.germToFunctionField U).hom.codRestrict A ha
  obtain ⟨b,hb,c,hc⟩ := Lattice.clearReg hu hx _ hr
  have hb' : ρ (j b) ≠ 0 := (h _ _ (X.S.algebraMap_germ_eq_germToFunctionField hx b)).mp
    ((X.S.mem_basicOpen b _ _).mp hb)
  have he : j b = j c * t := Subtype.ext (by
    change X.S.germToFunctionField U b = X.S.germToFunctionField U c * (t : X.F)
    change X.S.germToFunctionField U c = _ at hc
    rw [hc,mul_assoc,inv_mul_cancel₀ ht',mul_one])
  exact hb' (by rw [he,map_mul,ht,mul_zero])

private theorem invert {L : Type u} [Field L] {π : X.S ⟶ Z.S} {x : X.S}
    {A : Subring X.F} {ρ : A →+* L} (h : ∀ (t : A) (r : X.S.presheaf.stalk x),
      algebraMap _ X.S.functionField r = (t : X.F) → (IsUnit r ↔ ρ t ≠ 0))
    {f : Z.F} (hf : Reg (π x) f) {b : A} (hb : RestrictsFunction π f (b : X.F))
    (hb' : ρ b ≠ 0) : Reg (π x) f⁻¹ := by
  obtain ⟨a,rfl⟩ := hf
  have hu : IsUnit (π.stalkMap x a) :=
    (h b _ (restrictUnique (Session1.restrict_germ π x a) hb)).mpr hb'
  obtain ⟨u,he⟩ := (isUnit_map_iff (π.stalkMap x).hom a).mp hu
  rw [← he]
  exact ⟨↑u⁻¹,by simp⟩

theorem restrictSub {π : X.S ⟶ Z.S} {a b : Z.F} {s t : X.F}
    (ha : RestrictsFunction π a s) (hb : RestrictsFunction π b t) :
    RestrictsFunction π (a-b) (s-t) := by
  obtain ⟨x,rfl,rfl⟩ := ha
  obtain ⟨y,rfl,rfl⟩ := hb
  exact ⟨x-y,map_sub _ _ _,map_sub (π.stalkMap _).hom _ _⟩

theorem restrictTest {π : X.S ⟶ Z.S} {a : Z.F} {s : X.F}
    (ha : RestrictsFunction π a s) (d l n : ℕ) :
    RestrictsFunction π (test d l n a) (test d l n s) :=
  restrictMul (restrictPow (restrictMul ha (restrictSub (restrictPow ha d)
    ⟨1,map_one _,map_one (π.stalkMap _).hom⟩)) l) (restrictPow ha n)

theorem geometric (R : Bundle N) (π : R.T.S ⟶ Z.S) {a b : R.T.F}
    (ha : a ≠ 0) (hab : a ≠ b) {f μ : Z.F} (hb : RestrictsFunction π f b)
    (u : Polynomial Y.F) (hu : 0 < u.natDegree)
    (hc : RestrictsFunction π μ (u.eval₂ R.ι R.ζ)) :
    ∃ (d l n : ℕ) (x : R.T.S),
      a - test d l n (u.eval₂ R.ι R.ζ) ≠ 0 ∧
      Reg (π x) (f-test d l n μ)⁻¹ ∧
      ¬ Reg x (a-test d l n (u.eval₂ R.ι R.ζ))⁻¹ := by
  let V : Z.S.Opens := ⟨{x | Reg x f} ∩ {x | Reg x μ},
    (FiniteCover.regOpen f).inter (FiniteCover.regOpen μ)⟩
  let η := genericPoint R.T.S
  have hv : π η ∈ V := by
    obtain ⟨r,hr,_⟩ := hb
    obtain ⟨s,hs,_⟩ := hc
    exact ⟨⟨r,hr⟩,⟨s,hs⟩⟩
  obtain ⟨W,hw,hW,_⟩ := exists_isAffineOpen_mem_and_subset
    (show R.π η ∈ (⊤ : Y.S.Opens) from trivial)
  let := (show Nonempty W from ⟨⟨_,hW⟩⟩)
  obtain ⟨U,hU,hη,hle⟩ := exists_isAffineOpen_mem_and_subset
    (show η ∈ (π ⁻¹ᵁ V) ⊓ (R.π ⁻¹ᵁ W) from ⟨hv,hW⟩)
  let := (show Nonempty U from ⟨⟨_,hη⟩⟩)
  obtain ⟨S,hs,h⟩ := finiteSections R ⟨W,hw⟩ U hU (hle.trans inf_le_right)
  obtain ⟨A,ρ,d,l,n,hi,hA,t,ht,ht0,ht'⟩ :=
    specializeAway R.ι R.ζ R.trans R.rational u hu a ha
      (insert (a-b) (insert (a-b)⁻¹ S)) ((hs.insert _).insert _)
  have hsec := h A hi (fun s hs => hA (.inr (.inr hs)))
  obtain ⟨x,hx,hx'⟩ := centre hU A ρ hsec
  refine ⟨d,l,n,x,ht ▸ ht',?_,ht ▸ noInverse hU A ρ hsec hx hx' t ht0 ht'⟩
  let v : A := ⟨a-b,hA (.inl rfl)⟩
  let w : A := ⟨(a-b)⁻¹,hA (.inr (.inl rfl))⟩
  have hvw : v*w = 1 := Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.mpr hab))
  have hh : ρ (t-v) ≠ 0 := by
    rw [map_sub,ht0,zero_sub,neg_ne_zero]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul,hvw,map_one] : ρ v * ρ w = 1)
  have hval : ((t-v : A) : R.T.F) = b - test d l n (u.eval₂ R.ι R.ζ) := by
    change (t : R.T.F) - (a-b) = _
    rw [ht]
    abel
  refine invert hx' ?_ (hval.symm ▸ restrictSub hb (restrictTest hc d l n)) hh
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := (hle hx).1
  refine ⟨r-(s*(s^d-1))^l*s^n,?_⟩
  simp only [test,map_sub,map_mul,map_pow,map_one,hr,hs]

end BCHM.Comparison.PencilRoots
end
end
