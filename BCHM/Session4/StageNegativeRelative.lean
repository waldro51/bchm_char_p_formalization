module

public import BCHM.Session4.ExPullback
import BCHM.Session5.Twists

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- Replacing both transforms in a comparison by a relatively linearly
equivalent pair leaves its graph difference unchanged. -/
theorem negativeOfRelLinTransport (φ : BirationalContraction π) (hx : IsNormal X.S)
    {D A : Divisor X} {D' A' : Divisor φ.Y}
    (hD : RCartier D) (hA : RCartier A) (hA' : RCartier A')
    (hTD : TransformsTo φ D D') (hTA : TransformsTo φ A A')
    (hrel : RelLinEq π D A) (hneg : Negative φ D D') :
    Negative φ A A' := by
  obtain ⟨_,V,hV,hV'⟩ := transportRelation hx φ hrel hTD hTA
  obtain ⟨L,hL,_,_⟩ := pullbackExists hx φ.normalW φ.a D hD
  obtain ⟨M,hM,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b D' hneg.1.1
  have hL' : PullsTo φ.a A (L-V) := by
    have h := pullsSub φ.a hL hV
    rwa [sub_sub_cancel] at h
  have hM' : PullsTo φ.b A' (M-V) := by
    have h := pullsSub φ.b hM hV'
    rwa [sub_sub_cancel] at h
  refine ⟨⟨hA',fun E => ?_⟩,fun E hE he => ?_⟩
  · obtain ⟨d,d',hd,hd',hle,he⟩ := hneg.1.2 E
    rw [hd.unique (hL E) hx,hd'.unique (hM E) φ.normal] at hle he
    exact ⟨(L-V) E,(M-V) E,hL' E,hM' E,
      by simp only [Finsupp.sub_apply]; exact sub_le_sub_right hle _,
      fun h => by simp only [Finsupp.sub_apply]; rw [he h]⟩
  · obtain ⟨d,d',hd,hd',hlt⟩ := hneg.2 E hE he
    rw [hd.unique (hL E) hx,hd'.unique (hM E) φ.normal] at hlt
    exact ⟨(L-V) E,(M-V) E,hL' E,hM' E,
      by simp only [Finsupp.sub_apply]; exact sub_lt_sub_right hlt _⟩

end BCHM.BPF
end
