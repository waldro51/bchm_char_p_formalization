module

public import BCHM.Types.Comparison
public import BCHM.Session2.ResolutionProduct
public import BCHM.Divisors
import BCHM.Session2.ResolutionFanDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.StalkDimension
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! Codimension-one data on a finite normalization. Smallness over
a common normal target ensures that the height-one points and their
orders are unchanged even though the original source need not be normal. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.NormalFan
open Resolution
variable {k : Type u} [Field k] {X Y Z W : Variety k} {m : ℕ}
    {F : Fan m} {T U : FanModel F W} {i : Fin m}

structure Mark (a : Modification Y X) where
  finite : AlgebraicGeometry.IsFinite a.f
  prime : Prime Y ≃ Prime X
  place : ∀ P, a.f P.val = (prime P).val
  order : ∀ P t, ord P (a.pull t) = ord (prime P) t

theorem finiteSmall (a : Modification Y X) (ha : AlgebraicGeometry.IsFinite a.f) : Small a := by
  intro P
  let := (a.f.residueFieldMap P.val).hom.toAlgebra
  have := a.f.finite_residueField_of_quasiFiniteAt P.val (a.f.quasiFiniteAt P.val)
  have he := FanBlowup.codimension a P.val
  change Order.coheight (a.f P.val) =
    Cardinal.toENat (Algebra.trdeg (X.S.residueField (a.f P.val)) (Y.S.residueField P.val)) +
      Order.coheight P.val at he
  rw [trdeg_eq_zero,map_zero,zero_add,P.property] at he
  exact he

theorem mark (a : Modification Y X) (ha : AlgebraicGeometry.IsFinite a.f)
    (g : Modification X Z) (hz : IsNormal Z.S) (hg : Small g) : Nonempty (Mark a) := by
  let f (P : Prime Y) : Prime X := ⟨_,finiteSmall a ha P⟩
  let b := compose g a
  have hi : Function.Injective f := by
    intro P Q h
    exact (b.primeOver hz ⟨_,hg (f Q)⟩).unique
      (congrArg (fun t : Prime X => g.f t.val) h) rfl
  have hs : Function.Surjective f := by
    intro P
    obtain ⟨Q,hQ⟩ := (b.primeOver hz ⟨_,hg P⟩).exists
    exact ⟨Q,(g.primeOver hz ⟨_,hg P⟩).unique hQ rfl⟩
  refine ⟨⟨ha,Equiv.ofBijective f ⟨hi,hs⟩,fun _ => rfl,fun P t => ?_⟩⟩
  obtain ⟨z,rfl⟩ := g.pull.surjective t
  exact (ord_pull b hz P.val (hg (f P)) z).trans (ord_pull g hz (f P).val (hg (f P)) z).symm

namespace Mark

variable {a : Modification Y X} (R : Mark a)

def lift (D : Divisor X) : Divisor Y := D.comapDomain R.prime R.prime.injective.injOn

theorem coeff (D : Divisor X) (P : Prime Y) : R.lift D P = D (R.prime P) := rfl

theorem cartier {D : Divisor X} (h : Cartier D) : Cartier (R.lift D) := by
  intro y
  obtain ⟨U,t,hy,ht,he⟩ := h (a.f y)
  refine ⟨a.f ⁻¹ᵁ U,a.pull t,hy,(map_ne_zero_iff _ a.pull.injective).mpr ht,fun P hP => ?_⟩
  rw [R.coeff,R.order]
  exact he _ (by rw [← R.place];exact hP)

include R in
theorem factorial (h : QFactorial X) : QFactorial Y := by
  intro D hD
  let H := D.comapDomain R.prime.symm R.prime.symm.injective.injOn
  obtain ⟨r,hr,hc⟩ := h H (fun P => hD (R.prime.symm P))
  have he : r • D = R.lift (r • H) := by
    ext P
    rw [R.coeff,Finsupp.smul_apply,Finsupp.smul_apply]
    change r • D P = r • D (R.prime.symm (R.prime P))
    rw [Equiv.symm_apply_apply]
  exact ⟨r,hr,he.symm ▸ R.cartier hc⟩

include R in
theorem small (g : Modification X Z) (hg : Small g) : Small (compose g a) := by
  intro P
  change Order.coheight (g.f (a.f P.val)) = 1
  rw [R.place];exact hg _

theorem pulls (g : Modification X Z) {D : Divisor Z} {B : Divisor X} (h : PullsTo g D B) :
    PullsTo (compose g a) D (R.lift B) := by
  intro P
  obtain ⟨V,r,c,t,hV,ht,he,hB⟩ := h (R.prime P)
  refine ⟨V,r,c,t,?_,ht,he,?_⟩
  · change g.f (a.f P.val) ∈ V
    rw [R.place]
    exact hV
  · change B (R.prime P) = ∑ i, c i * (ord P (a.pull (g.pull (t i))) : ℝ)
    simp only [R.order,hB]

theorem section_iff {D : Divisor X} {V : X.S.Opens} {n : ℕ} {t : X.F} :
    IsSection (R.lift D) (a.f ⁻¹ᵁ V) n (a.pull t) ↔ IsSection D V n t := by
  simp only [IsSection,map_eq_zero_iff _ a.pull.injective,R.coeff,R.order]
  constructor
  · rintro (h|h)
    · exact .inl h
    right
    intro Q hQ
    obtain ⟨P,rfl⟩ := R.prime.surjective Q
    exact h P (by change a.f P.val ∈ V;rw [R.place];exact hQ)
  exact Or.imp_right (fun h P hP => h _ (by rw [← R.place];exact hP))


theorem generates {D : Divisor X} {n : ℕ} {t : X.F} {y : Y.S}
    (h : GeneratesAt D n t (a.f y)) : GeneratesAt (R.lift D) n (a.pull t) y := by
  obtain ⟨ht,V,hV,he⟩ := h
  exact ⟨(map_ne_zero_iff _ a.pull.injective).mpr ht,a.f ⁻¹ᵁ V,hV,fun P hp =>
    by rw [R.coeff,R.order];exact he _ (by rw [← R.place];exact hp)⟩

theorem descends {D : Divisor X} {n : ℕ} {t : X.F} {x : X.S}
    (h : ∀ y, a.f y = x → GeneratesAt (R.lift D) n (a.pull t) y) :
    GeneratesAt D n t x := by
  let O := {y : Y.S | GeneratesAt (R.lift D) n (a.pull t) y}
  have ho : IsOpen O := by
    refine isOpen_iff_forall_mem_open.mpr fun y hy => ?_
    obtain ⟨ht,V,hV,he⟩ := hy
    exact ⟨V,fun z hz => ⟨ht,V,hz,he⟩,V.isOpen,hV⟩
  have := R.finite
  let A : X.S.Opens := ⟨_,(a.f.isClosedMap _ ho.isClosed_compl).isOpen_compl⟩
  obtain ⟨y,hy⟩ := Resolution.surjective a x
  refine ⟨(map_ne_zero_iff _ a.pull.injective).mp (h y hy).1,A,?_,fun Q hQ => ?_⟩
  · rintro ⟨z,hz,hzx⟩
    exact hz (h z hzx)
  obtain ⟨P,rfl⟩ := R.prime.surjective Q
  have hp : P.val ∈ O := by_contra (fun hz => hQ ⟨P.val,hz,R.place P⟩)
  obtain ⟨_,V,hV,he⟩ := hp
  rw [← R.order]
  exact he P hV

end Mark

end BCHM.Comparison.NormalFan
end
