module

public import BCHM.Session2.ResolutionReturn
public import BCHM.Session2.ResolutionWall
public import BCHM.Session3.LocalFlips
import BCHM.Session3.AmpleModels
import BCHM.Session2.ResolutionPolar
import BCHM.Session4.ExDimension
import Mathlib.Tactic.Ring

/-! Form the ample model of the pencil over its full, generally
nonaffine base. In the blowup construction we need smallness, so
the local section tests suffice without any factoriality assumption
on the local ample models. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session3 Session3.Models
variable {k : Type u} [Field k] {X Y W Z : Variety k}

def Model (D : Divisor X) : Prop :=
  ∃ (Y : Variety k) (a : Modification Y X) (G : Divisor Y),
    IsNormal Y.S ∧ Small a ∧ PushesTo a G D ∧ Ample a.f G

private theorem divide {D : Divisor X} {m : ℕ} (hm : 0 < m) (h : Model (m • D)) : Model D := by
  obtain ⟨Y,a,G,hy,hs,hp,ha⟩ := h
  refine ⟨Y,a,(m : ℝ)⁻¹ • G,hy,hs,?_,Glue.scale ha (inv_pos.mpr (Nat.cast_pos.mpr hm))⟩
  intro P Q he
  rw [Finsupp.smul_apply,hp P Q he,Finsupp.nsmul_apply,smul_eq_mul,nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

private theorem shift (hx : IsNormal X.S) {D L : Divisor X} (hd : IntegralDiv D)
    (hl : Cartier L) (h : Model D) : Model (D-L) := by
  obtain ⟨Y,a,G,hy,hs,hp,ha⟩ := h
  have hrat : RationalDiv G := by
    intro E
    let P : Prime X := ⟨_,hs E⟩
    obtain ⟨z,hz⟩ := hd P
    exact ⟨z,by rw [hp P E rfl,hz]; simp⟩
  obtain ⟨m,hm,ha'⟩ := Session3.Models.ampleMultiple hrat ha
  obtain ⟨F,hF,h⟩ := Resolution.pull_cartier a hx _ (cartierNat hl m)
  have hf : PushesTo a F (m • L) := by
    intro P Q he
    obtain ⟨V,t,hv,_,hv',he'⟩ := h P.val
    rw [he' Q (he.symm ▸ hv),hv' P hv,a.ord_pull hx hy Q P he]
  have hang := Resolution.ample_twist hy a _ F ha' hF (by
    intro x
    obtain ⟨V,t,hv,ht,_,ht'⟩ := h x
    exact ⟨V,a.pull t,hv,(map_ne_zero_iff _ a.pull.injective).mpr ht,ht'⟩)
  apply divide hm
  refine ⟨Y,a,m • G-F,hy,hs,?_,0,fun _ => 1,fun _ => m • G-F,
    fun _ => ⟨one_pos,hang⟩,by simp⟩
  intro P Q he
  rw [smul_sub,Finsupp.sub_apply,Finsupp.sub_apply,hf P Q he,Finsupp.nsmul_apply,
    Finsupp.nsmul_apply,hp P Q he]
  rfl

variable [IsAlgClosed k]

private theorem localTests (f : Modification Y X) (hx : IsNormal X.S)
    (hf : Small f) {P : Divisor Y} {D L : Divisor X} (hd : IntegralDiv D)
    (hp : PushesTo f P D) (hl : Cartier L) (h : FinitelyGeneratedOver f.f P) (x : X.S) :
    ∃ (U : X.S.Opens) (hu : (U : Set X.S).Nonempty) (d : ℕ), x ∈ U ∧
      IsAffineOpen U ∧ 0 < d ∧ Controls (Open.divisor (Y := Open.openPart X U hu) U.ι (D-L)) d := by
  obtain ⟨U,hU,hx',_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hu : (U : Set X.S).Nonempty := ⟨_,hx'⟩
  let T := Open.openPart X U hu
  let j : T.S ⟶ X.S := U.ι
  have ht : IsNormal T.S := Open.normalOpenPart X hx U
  have : IsAffine T.S := hU
  have hfg : FinitelyGeneratedOver (X := T) (U := T) (𝟙 T.S) (Open.divisor j D) := by
    have hs : Small (Modification.identity T) := fun Q => Q.property
    have he (R : Prime Y) (Q : Prime T) (hR : f.f R.val = j ((Modification.identity T).f Q.val)) :
        P R = Open.divisor j D Q := hp (Open.prime j Q) R hR
    have ho := WallGeneration.restrict f hx hf (.identity T) ht hs j P _ he Set.univ
      (fun V _ _ => h V)
    intro V hV
    have : Nonempty ((Modification.identity T).f ⁻¹ᵁ V.val) := hV
    exact ho V (fun _ _ => trivial)
  have hi : IntegralDiv (Open.divisor j D) := fun Q => hd (Open.prime j Q)
  have hm : Model (Open.divisor j D) :=
    small_of_generation ht _ hi 1 one_pos (by rw [one_smul]; exact hfg)
  have hh : Model (Open.divisor j (D-L)) := by
    rw [show Open.divisor j (D-L) = Open.divisor j D - Open.divisor j L by ext; rfl]
    exact shift ht hi (Open.cartier j hl) hm
  obtain ⟨Z,b,G,hz,hs,hb,ha⟩ := hh
  have hD : IntegralDiv (Open.divisor j (D-L)) := by
    intro Q
    obtain ⟨n,hn⟩ := hd (Open.prime j Q)
    obtain ⟨r,hr⟩ := integralOfCartier hl (Open.prime j Q)
    exact ⟨n-r,by rw [Open.coeff,Finsupp.sub_apply,hn,hr,Int.cast_sub]⟩
  obtain ⟨r,hr,hfg'⟩ := modelGeneration ht _ hD b G hz hs hb ha
  obtain ⟨d,hd',hc⟩ := controls_of_generation ht _ r hr hfg'
  exact ⟨U,hu,d,hx',hU,hd',hc⟩

theorem globalModel (f : Modification Y X) (hx : IsNormal X.S)
    (hf : Small f) {P : Divisor Y} {D : Divisor X} (hd : IntegralDiv D)
    (hp : PushesTo f P D) (h : FinitelyGeneratedOver f.f P) : Model D := by
  obtain ⟨L,hL,_,hl⟩ := effective_bound hx D
  have hd' : IntegralDiv (D-L) := by
    intro P
    obtain ⟨a,ha⟩ := hd P
    obtain ⟨b,hb⟩ := integralOfCartier hL P
    exact ⟨a-b,by rw [Finsupp.sub_apply,ha,hb,Int.cast_sub]⟩
  choose U hu d hmem hU hpos hc using localTests f hx hf hd hp hL h
  have := X.compact
  obtain ⟨m,hm,hcov⟩ := common_multiple U hmem d hpos
  have hD : IntegralDiv (m • (D-L)) := by
    intro Q
    obtain ⟨z,hz⟩ := hd' Q
    exact ⟨(m : ℤ)*z,by simp [Finsupp.nsmul_apply,nsmul_eq_mul,hz]⟩
  obtain ⟨Z,a,G,hz,ha,hp',htest⟩ :=
    vanishing_model hx (m • (D-L)) (nsmul_nonpos (sub_nonpos.mpr hl) _) hD
  have hs : Small a := by
    intro Q
    obtain ⟨x,hx',hdiv⟩ := hcov (a.f Q.val)
    let T := Open.openPart X (U x) (hu x)
    let j : T.S ⟶ X.S := (U x).ι
    have : IsAffine T.S := hU x
    obtain ⟨W,b,i,hi,_,hw,hsq,hri⟩ := Glue.base_open (T := T) a hz j rfl
    have ha' := Open.ampleCartier i j hsq hri ha
    have hp'' : PushesTo b (Open.divisor i G) (m • Open.divisor j (D-L)) := by
      rw [show m • Open.divisor j (D-L) = Open.divisor j (m • (D-L)) by ext; rfl]
      exact Glue.pushes a b i j hsq hp'
    have htest' := Glue.restrict_tests a b i j hsq (D-L) m G htest
    have hs := hc x m hm hdiv W b _ hw ha' hp'' htest'
    have hr : Q.val ∈ Set.range i := by rw [hri,show Set.range j = _ from (U x).range_ι]; exact hx'
    obtain ⟨R,rfl⟩ := Open.prime_of_image i Q hr
    change Order.coheight ((i ≫ a.f) R.val) = 1
    rw [hsq,Scheme.Hom.comp_apply,coheight_eq_of_isOpenImmersion j]
    exact hs R
  have hneg : Model (D-L) := divide hm
    ⟨Z,a,G,hz,hs,hp',0,fun _ => 1,fun _ => G,fun _ => ⟨one_pos,ha⟩,by simp⟩
  have hL' : Cartier (-L) := by simpa using cartierInt hL (-1)
  simpa using shift hx hd' hL' hneg

end BCHM.Comparison.PencilReturn
end
end
