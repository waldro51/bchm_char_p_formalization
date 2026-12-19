module

public import BCHM.Session3.GStepsLeadingSupport
import BCHM.Session2.Sections
import Mathlib.Algebra.Order.Ring.Cast

/-! The comparison yields a leading chart over the entire complement
ring. Its period and conductor are independent of the row lengths. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y : Chart T}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup}

attribute [local instance] Variety.scalars

variable {u : T.F → ℝ} {A : Subalgebra k T.F}

private theorem weight_restrict (A : Subalgebra k T.F) (hw : Weight T u) :
    ValuationOn k A (fun f => u f.val) := by
  have hn (f : A) (hf : f ≠ 0) : f.val ≠ 0 := fun h => hf (Subtype.ext h)
  exact ⟨fun f g hf hg => hw.2.2.1 _ _ (hn f hf) (hn g hg),fun c _ => hw.2.1 c,
    fun f g hf hg hs => hw.2.2.2 _ _ (hn f hf) (hn g hg) (hn (f+g) hs)⟩

private theorem order_restrict (A : Subalgebra k T.F) (hv : Weight T Y.v) :
    ValuationOn k A (fun f => ord Y.S (Y.ι f.val)) := by
  obtain ⟨hm,hs,ha⟩ := weight_restrict A hv
  refine ⟨fun f g hf hg => Int.cast_injective (α := ℝ) ?_,
    fun c hc => Int.cast_injective (α := ℝ) ?_,fun f g hf hg h => ?_⟩
  · rw [Int.cast_add]; exact hm f g hf hg
  · rw [Int.cast_zero]; exact hs c hc
  · apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_min]
    exact ha f g hf hg h

structure Represents (R : Transform V) (u : T.F → ℝ) (Λ : Divisor V.T)
    (L : LeadingChart V.K.K Λ A) : Prop where
  order : ∀ f : A, L.a f = ord Y.S (Y.ι f.val)
  value : ∀ f : A, L.u f = u f.val
  shift : ∀ f : A, L.G f = R.G f.val
  scale : L.q = (Y.q:ℝ)

theorem leading_chart [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hc : FullComparison p V) (R : Transform V) (he : (A : Set T.F) = Y.C)
    (invert : Inverts C) (hQ : Y.Q u 1) (hx : ∀ x, Center Y.Y (u ∘ Y.ι.symm) x → x ∈ Y.S.locus) (hu : NonnegativeOn Y.C u)
    (hv : Weight T Y.v) (hw : Weight T u) :
    ∃ (Λ : Divisor V.T) (L : LeadingChart V.K.K Λ A),
      RationalPair V.K.K Λ ∧ Related V (C.R.K+C.Δ) (V.K.K+Λ) Y.q ∧ Represents R u Λ L ∧
      ∀ m (D : Fin m → Divisor V.T), (∀ i, marked V (D i)) →
        Fractions Λ (V.K.K+Λ) D := by
  obtain ⟨Λ,hΛ,hgraph,hfrac⟩ := compared_bare hc
  obtain ⟨I,N,hI,hreal⟩ := conductor_ideal hc
  obtain ⟨r,hr,hcart⟩ := V.index
  choose l hl using fun m : ℕ => leads_exists V (C.t^m)
  have hn (f : A) (hf : f ≠ 0) : f.val ≠ 0 := fun h => hf (Subtype.ext h)
  have hm (f : A) : f.val ∈ Y.C := he ▸ f.property
  have := C.setup.affine
  have := C.setup.finite
  let L : LeadingChart V.K.K Λ A :=
    { base := C.U.T
      π := V.τ.f
      affine := isAffine_of_isAffineHom C.setup.base
      proj := V.τ.projective
      H := V.H
      ample := V.ample
      rational := V.index
      a := fun f => ord Y.S (Y.ι f.val)
      u := fun f => u f.val
      order := order_restrict A hv
      value := weight_restrict A hw
      nonneg := fun f _ => hu _ (hm f)
      G := fun f => R.G f.val
      shifts := fun f hf => ⟨R.positive _ (hm f) (hn f hf),(R.shift _ (hm f) (hn f hf)).1⟩
      add := fun f g hf hg => R.add (hm f) (hm g) (hm (f*g)) (hn f hf) (hn g hg)
      frac := fun m f hf => hfrac m _ (fun i => R.mark _ (hm (f i)) (hn _ (hf i)))
      period := r
      pos := hr
      lead := fun m => (l m).comp A.val.toLinearMap
      sections := by
        intro m _ hmr
        refine ⟨?_,fun f hf => R.periodic (hl m) (hm f) (hn f hf)⟩
        obtain ⟨d,rfl⟩ := hmr
        rw [mul_comm,mul_smul]
        exact cartierNat hcart d
      ideal := I
      nonzero := hI
      realize := by
        refine ⟨N,fun m hm _ s hs hsec => ?_⟩
        obtain ⟨f,hf,h0,hord,hL⟩ := realize_lead (hl m) hs (hreal m hm s hsec)
        refine ⟨⟨f,show f ∈ (A : Set T.F) by rwa [he]⟩,fun h => h0 (congrArg Subtype.val h),hord,hL⟩
      q := Y.q
      qpos := Rat.cast_pos.mpr Y.slope.1
      bound := fun m f w hf => R.support hp hc hΛ hgraph invert hQ hx hu
        (fun i => (f i).val) w (fun i => ⟨hm _,hn _ (hf i).1,(hf i).2⟩) }
  exact ⟨Λ,L,hΛ,hgraph,⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,rfl⟩,hfrac⟩

end BCHM.Graphs.SystemGap
end
