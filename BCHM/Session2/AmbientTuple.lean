module

public import BCHM.Session2.LocalOrders
import BCHM.Session2.LatticeClear
import BCHM.Session2.ResolutionProduct
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An affine cover by generating sections of a common ample power.
We record all simultaneous lifts of their coordinates to the affine
base. The resulting ideal is the unit ideal at each point where the
map on local rings is surjective. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Ambient
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {r : ℕ}

structure Cover (X : Variety k) (r : ℕ) where
  s : Fin r → X.F
  nonzero : ∀ i, s i ≠ 0
  U : Fin r → X.S.Opens
  affine : ∀ i, IsAffineOpen (U i)
  cover : ∀ x : X.S, ∃ i, x ∈ U i
  ratio : ∀ x i, x ∈ U i → ∀ j, Reg x (s j / s i)
  unit : ∀ x i, x ∈ U i → ∀ j, Reg x (s i / s j) → x ∈ U j

theorem power {D : Divisor X} {s : X.F} {m n : ℕ} (hn : 0 < n) (x : X.S) :
    GeneratesAt D (m*n) (s^n) x ↔ GeneratesAt D m s x := by
  have h (P : Prime X) :
      (ord P (s^n) : ℝ) + ((m*n:ℕ):ℝ)*D P = (n:ℝ)*((ord P s:ℝ)+m*D P) := by
    simp only [ord,Scheme.ord_pow]
    push_cast
    ring
  have hn' : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  constructor
  · rintro ⟨hu,V,hV,he⟩
    refine ⟨fun e => hu (by rw [e,zero_pow hn.ne']),V,hV,fun P hP => ?_⟩
    exact (mul_eq_zero.mp ((h P).symm.trans (he P hP))).resolve_left hn'
  rintro ⟨hu,V,hV,he⟩
  exact ⟨pow_ne_zero _ hu,V,hV,fun P hP => by rw [h,he P hP,mul_zero]⟩

theorem ratio {D : Divisor X} {s t : X.F} {m : ℕ} (hx : IsNormal X.S)
    (ht : t ∈ Sections (m • D)) (x : X.S) (hg : GeneratesAt D m s x) :
    Reg x (t/s) := by
  obtain ⟨hs,V,hv,he⟩ := hg
  refine regOfLocal hx ?_
  rw [div_eq_mul_inv]
  have hi : Local (-(m • D)) x s⁻¹ := .inr fun P hp => by
    have h := he P (hp.mem_open V.isOpen hv)
    simp only [Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul,ord,
      Scheme.ord_inv,Int.cast_neg] at h ⊢
    linarith only [h]
  simpa using localMul (ht x) hi

theorem exchange {D : Divisor X} {s t : X.F} {m : ℕ} (ht : t ∈ Sections (m • D))
    (ht' : t ≠ 0) (x : X.S) (hg : GeneratesAt D m s x) (h : Reg x (s/t)) :
    GeneratesAt D m t x := by
  obtain ⟨hs,V,hv,he⟩ := hg
  obtain ⟨z,hz⟩ := h
  obtain ⟨U,hu,f,rfl⟩ := X.S.presheaf.exists_germ_eq z
  have : Nonempty U := ⟨⟨x,hu⟩⟩
  rw [X.S.algebraMap_germ_eq_germToFunctionField hu] at hz
  refine ⟨ht',V ⊓ U,⟨hv,hu⟩,fun P hp => ?_⟩
  have h1 : 0 ≤ ord P (s/t) := by
    rw [← hz,← X.S.algebraMap_germ_eq_germToFunctionField hp.2]
    exact Scheme.ord_algebraMap_nonneg (fun e => div_ne_zero hs ht'
      (by rw [← hz,← X.S.algebraMap_germ_eq_germToFunctionField hp.2,e,map_zero]))
  have h2 : 0 ≤ (ord P t:ℝ) + (m • D) P :=
    (ht P.val).resolve_left ht' P (specializes_refl _)
  have h3 := he P hp.1
  rw [ord,Scheme.ord_div _ hs ht'] at h1
  rw [Finsupp.smul_apply,nsmul_eq_mul] at h2
  have h4 : (ord P t:ℝ) ≤ ord P s := by exact_mod_cast sub_nonneg.mp h1
  linarith only [h2,h3,h4]

theorem cover [IsAffine W.S] (hx : IsNormal X.S) (π : X.S ⟶ W.S) (hp : ProjectiveOver π) :
    ∃ r, Nonempty (Cover X r) := by
  obtain ⟨D,hD,_⟩ := effectiveAmple hx hp
  choose n t V hn ht hv hav hg using fun x => hD.2 ⟨⊤,isAffineOpen_top _⟩ x trivial
  have := X.compact
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (V x : Set X.S)) (fun x => (V x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hv x⟩)
  let e := (Fintype.equivFin S).symm
  let m := ∏ x ∈ S, n x
  have hm : 0 < m := Finset.prod_pos fun x _ => hn x
  choose u hu using fun i => (Finset.dvd_prod_of_mem n (e i).property : n (e i) ∣ m)
  have hpos (i) : 0 < u i := Nat.pos_of_ne_zero fun h => hm.ne' ((hu i).trans (by rw [h,mul_zero]))
  let s := fun i => t (e i) ^ u i
  have hsec (i) : s i ∈ Sections (m • D) := by
    have h : t (e i) ∈ Sections (n (e i) • D) := fun y => sectionOn.mp (ht (e i)) y trivial
    unfold m
    rw [hu i,Nat.mul_comm,mul_smul]
    exact fun y => localPow (h y) _
  have he (i) (x : X.S) : x ∈ V (e i) ↔ GeneratesAt D m (s i) x := by
    unfold s m
    rw [hu i,power (hpos i),hg]
    exact and_iff_right trivial
  have hs (i) : s i ≠ 0 := ((he i _).mp (hv _)).1
  refine ⟨_,⟨⟨s,hs,fun i => V (e i),fun i => hav _,?_,?_,?_⟩⟩⟩
  · intro y
    obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ y))
    exact ⟨e.symm ⟨x,hx⟩,by simpa using hy⟩
  · exact fun x i hi j => ratio hx (hsec j) x ((he i x).mp hi)
  · exact fun x i hi j hj => (he j x).mpr (exchange (hsec j) (hs j) x ((he i x).mp hi) hj)

def scalar (π : X.S ⟶ W.S) : Γ(W.S,⊤) →+* X.F :=
  letI : Nonempty (π ⁻¹ᵁ (⊤ : W.S.Opens)) := ⟨⟨genericPoint X.S,trivial⟩⟩
  (X.S.germToFunctionField (π ⁻¹ᵁ ⊤)).hom.comp (π.app ⊤).hom

theorem scalarAt (π : X.S ⟶ W.S) (x : X.S) (s : Γ(W.S,⊤)) :
    algebraMap (X.S.presheaf.stalk x) X.S.functionField
      (π.stalkMap x (W.S.presheaf.germ ⊤ (π x) trivial s)) = scalar π s := by
  have : Nonempty (π ⁻¹ᵁ (⊤ : W.S.Opens)) := ⟨⟨x,trivial⟩⟩
  rw [π.germ_stalkMap_apply ⊤ x trivial,X.S.algebraMap_germ_eq_germToFunctionField (show x ∈ π ⁻¹ᵁ (⊤ : W.S.Opens) from trivial)]
  rfl

theorem scalarComp (π : X.S ⟶ W.S) (a : Modification Y X) (s : Γ(W.S,⊤)) :
    a.pull (scalar π s) = scalar (a.f ≫ π) s := by
  let y := genericPoint Y.S
  rw [← scalarAt π (a.f y),Resolution.stalk_comm,← scalarAt _ y,Scheme.Hom.stalkMap_comp]
  rfl

namespace Cover
variable (F : Cover X r) (π : X.S ⟶ W.S)

structure Row where
  b : Fin r → Γ(W.S,⊤)
  t : X.F
  eq : ∀ i, scalar π (b i) = t * F.s i

def generator (z : F.Row π × Fin r) := z.1.b z.2

def ideal [IsAffine W.S] := Scheme.IdealSheafData.ofIdealTop
  (Ideal.span (Set.range (F.generator π)))

theorem lift [IsAffine W.S] (x : X.S) (hs : Function.Surjective (π.stalkMap x)) :
    ∃ z : F.Row π × Fin r, π x ∈ W.S.basicOpen (F.generator π z) := by
  obtain ⟨i,hi⟩ := F.cover x
  choose u hu using F.ratio x i hi
  choose w hw using fun j => hs (u j)
  let t := fun j => algebraMap (W.S.presheaf.stalk (π x)) W.S.functionField (w j)
  obtain ⟨s,hv,h⟩ := Lattice.clearTuple (isAffineOpen_top _) (Opens.mem_top (π x)) t
    (fun j => ⟨w j,rfl⟩)
  choose b hb using h
  have he (j) : scalar π (b j) = scalar π s / F.s i * F.s j := by
    have hh : W.S.presheaf.germ ⊤ (π x) trivial (b j) =
        W.S.presheaf.germ ⊤ (π x) trivial s * w j := by
      apply FaithfulSMul.algebraMap_injective _ W.S.functionField
      rw [map_mul,W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (π x)),
        W.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top (π x))]
      exact hb j
    rw [← scalarAt π x,hh,map_mul,map_mul,hw,hu,scalarAt]
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc,mul_comm (F.s j)]
  refine ⟨(⟨b,scalar π s / F.s i,he⟩,i),?_⟩
  have hz : scalar π (b i) = scalar π s := (he i).trans (div_mul_cancel₀ _ (F.nonzero i))
  have hh : IsUnit (W.S.presheaf.germ ⊤ (π x) trivial s) := (W.S.mem_basicOpen _ _ trivial).mp hv
  rw [← scalarAt π x,← scalarAt π x] at hz
  change π x ∈ W.S.basicOpen (b i)
  apply (W.S.mem_basicOpen _ _ trivial).mpr
  apply (isUnit_map_iff (π.stalkMap x).hom _).mp
  have h' := FaithfulSMul.algebraMap_injective _ X.S.functionField hz
  exact h'.symm ▸ hh.map (π.stalkMap x).hom

end Cover
end BCHM.Comparison.Ambient
end
