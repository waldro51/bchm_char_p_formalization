module

import BCHM.Session2.SourceWeight
public import BCHM.Session2.ResolutionPencilRatios
public import BCHM.Session2.LatticeDivisor
import BCHM.Session2.Residues
import BCHM.Session1.FrameRelations
import BCHM.Session1.Restriction
import BCHM.Session5.Centre
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! On a reduced prime an ample section admitting local lifts has all
sufficiently high powers in the image of global sections. Section
ratios in successive degrees give the ideal controlling this descent. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {H : Divisor X} {F : Prime X}

def ratios (hx : IsNormal X.S) (ν : Normalization F Y) (H : Divisor X) (s : Y.F) :
    Ratios.System Y.F where
  B n x := x*s^n ∈ Image ν (n • H)
  one := by
    rw [pow_zero,one_mul,zero_smul]
    exact ⟨1,fun _ => .inr fun P _ => by simp [ord],1,map_one _,map_one (ν.ι.stalkMap _).hom⟩
  zero := by
    intro n
    rw [zero_mul]
    exact ⟨0,fun _ => .inl rfl,0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩
  sub := by
    rintro n x y ⟨u,hu,a,ha,ha'⟩ ⟨v,hv,b,hb,hb'⟩
    exact ⟨u-v,fun z => localSub hx (hu z) (hv z),a-b,
      by rw [map_sub,ha,hb],by rw [map_sub,ha',hb',sub_mul]⟩
  mul := by
    intro n m x y hu hv
    rw [pow_add,mul_mul_mul_comm,add_smul]
    exact imageMul hu hv

theorem coverGenerator (hx : IsNormal X.S) (π : X.S ⟶ W.S) [IsAffine W.S]
    (hA : AmpleCartier π H) {x : X.S} {f : X.F} (h : Local H x f) :
    ∃ (n : ℕ) (g : X.F), 0 < n ∧ GeneratesAt (n • H) 1 g x ∧
      g ∈ Sections (n • H) ∧ g*f ∈ Sections ((n+1) • H) := by
  let M := Lattice.divisorial hx H
  let v : Fin 1 → X.F := fun _ => f
  have hv : v ∈ M.stalk x := h
  obtain ⟨V,hV,hh⟩ := M.near hv
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨(V : Set X.S)ᶜ,V.isOpen.isClosed_compl⟩)
  have he (y : X.S) : y ∉ (I.support : Set X.S) ↔ y ∈ V := by
    unfold I
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact not_not
  obtain ⟨d,t,hd,⟨ht,U,hU,hu⟩,hs,ht'⟩ := awaySection hx hA (I := I) x ((he x).mpr hV)
  have hs' : t ∈ Sections (d • H) := fun y => .inr fun P _ => by
    simpa only [Finsupp.smul_apply,nsmul_eq_mul] using hs P
  obtain ⟨l,hl⟩ := M.extendPower hx (cartierNat hA.1 d) hs' (fun y hy =>
    hh y ((he y).mp (ht' y (by simpa [GeneratesAt,nsmul_eq_mul] using hy))))
  let a := l+1
  refine ⟨a*d,t^a,Nat.mul_pos (Nat.succ_pos _) hd,⟨pow_ne_zero _ ht,U,hU,fun P hp => ?_⟩,
    fun y => ?_,fun y => ?_⟩
  · rw [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul,ord,Scheme.ord_pow,Int.cast_mul,
      Int.cast_natCast,Nat.cast_mul,mul_assoc,← mul_add]
    exact mul_eq_zero_of_right _ (hu P hp)
  · rw [mul_smul]
    exact localPow (hs' y) a
  · rw [add_smul,one_smul,add_comm,mul_smul]
    exact (Lattice.divisorial_twist hx (cartierNat (cartierNat hA.1 d) a) _).mp
      (hl a (Nat.le_succ _) y)

theorem coverRatio (hx : IsNormal X.S) (π : X.S ⟶ W.S) [IsAffine W.S]
    (hA : AmpleCartier π H) (hz : H F = 0) (ν : Normalization F Y) {s : Y.F}
    (hs : s ≠ 0) (y : Y.S) (hf : s ∈ LocalImage ν H (ν.ι y)) :
    ∃ x : Y.F, (ratios hx ν H s).good x ∧ x ≠ 0 ∧ Reg y x⁻¹ := by
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨n,g,hn,hg,hu,hv⟩ := coverGenerator hx π hA hf
  have ho : ord F g = 0 := by
    obtain ⟨_,U,hU,h⟩ := hg
    have hsp : F.val ⤳ ν.ι y := by
      rw [← ν.generic]
      exact (genericPoint_specializes _).map ν.ι.continuous
    simpa [hz] using h F (hsp.mem_open U.isOpen hU)
  have := primeDVR hx F
  obtain ⟨b,hb⟩ := restrictOfReg ν (show Reg F.val g from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr ho.ge)
  have hb' := (restrictInvOfOrdZero hx hg.1 ho hb).1
  let x := b / s^n
  refine ⟨x,⟨n,hn,?_,?_⟩,div_ne_zero hb' (pow_ne_zero n hs),?_⟩
  · change b / s^n * s^n ∈ Image ν (n • H)
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hs)]
    exact ⟨g,hu,hb⟩
  · change b / s^n * s^(n+1) ∈ Image ν ((n+1) • H)
    rw [pow_succ,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hs)]
    exact ⟨g*f,hv,restrictMul hb hf'⟩
  · obtain ⟨a,ha⟩ := regFromEquation hx (localPow hf n) _ (Lattice.eqnGen hg)
    have hr := restrict_germ ν.ι y a
    rw [ha] at hr
    have hh := restrictUnique (restrictMul (restrictPow hf' n) (restrict_inv hb hb')) hr
    exact ⟨_,hh.symm.trans (by unfold x;rw [inv_div,div_eq_mul_inv])⟩

theorem liftEventually (hx : IsNormal X.S) (a : Modification X W) [IsAffine W.S]
    (hA : AmpleCartier a.f H) (hz : H F = 0) (ν : Normalization F Y) {s : Y.F}
    (hs : s ≠ 0) (hf : ∀ y, s ∈ LocalImage ν H (ν.ι y)) :
    ∃ n : ℕ, ∀ m ≥ n, s^m ∈ Image ν (m • H) := by
  have := ν.finite
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  let π := ν.ι ≫ a.f
  let O : W.S.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have : Nonempty (π ⁻¹ᵁ O.1) := ⟨⟨genericPoint Y.S,trivial⟩⟩
  have : Nonempty (a.f ⁻¹ᵁ O.1) := ⟨⟨F.val,trivial⟩⟩
  have hval (V : ValuationSubring Y.F) (hV : ∀ x, (ratios hx ν H s).B 0 x → x ∈ V) :
      ∃ x : Y.F, (ratios hx ν H s).good x ∧ x ≠ 0 ∧ x⁻¹ ∈ V := by
    obtain ⟨y,_,hy⟩ := BCHM.Residues.centre π O (RingHom.id Y.S.functionField) V (by
      intro c
      let t := a.f.app O.1 c
      let u := X.S.germToFunctionField _ t
      have hu : u ∈ Sections (0 : Divisor X) := fun x =>
        Lattice.localOfReg (Lattice.regSection (x := x) trivial t)
      have hη : ν.ι (genericPoint Y.S) ∈ a.f ⁻¹ᵁ O.1 := trivial
      let g := X.S.presheaf.germ _ _ hη t
      apply hV
      change Y.S.germToFunctionField _ (π.app O.1 c) * s^0 ∈ Image ν (0 • H)
      rw [pow_zero,mul_one,zero_smul]
      refine ⟨u,hu,g,X.S.algebraMap_germ_eq_germToFunctionField hη t,?_⟩
      unfold g
      rw [Scheme.Hom.germ_stalkMap_apply] <;> rfl)
    obtain ⟨x,hx',hx0,t,ht⟩ := coverRatio hx a.f hA hz ν hs y (hf y)
    exact ⟨x,hx',hx0,ht ▸ hy t⟩
  obtain ⟨n,hn⟩ := (ratios hx ν H s).extension hval
  exact ⟨n,fun m hm => by simpa [ratios] using hn m hm⟩

end BCHM.Comparison.PencilReturn
end
end
