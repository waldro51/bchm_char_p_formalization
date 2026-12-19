module

public import BCHM.Session4.DirSecondCrepant
import BCHM.Session3.AmpleModels
import BCHM.Session4.DirAmple
import BCHM.Session5.MovAbsolute
import BCHM.Session5.MovNef
import BCHM.Session5.MovBases
import BCHM.Session5.GlobalFrames
import BCHM.Session5.TwistDescent
import BCHM.Session5.CanonicalTarget
import BCHM.Session5.Vertices
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Compose a relative polarization with a sufficiently large multiple
of a polarization on the base of a contraction. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Second
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Y : Variety k}
    {f : X.S ⟶ Y.S} {q : Y.S ⟶ U.S} {D G : Divisor X} {A : Divisor Y}

theorem restrictScale (hr : Restricts f A G) (t : ℝ) : Restricts f (t • A) (t • G) := by
  obtain ⟨n,c,L,M,h,rfl,rfl⟩ := hr
  exact ⟨n,fun i => t*c i,L,M,h,by simp only [Finset.smul_sum,smul_smul],
    by simp only [Finset.smul_sum,smul_smul]⟩

private theorem nefSpanned {π : X.S ⟶ U.S} (hx : IsNormal X.S)
    (hπ : ProjectiveOver π) (hc : Cartier D) (hs : Spanned D) : Nef π D := by
  refine (nefCurveCriterion π hπ hx _ (realCartier hc)).mpr fun C _ => ?_
  obtain ⟨s,hs⟩ := hs (C.f (genericPoint C.T.S))
  exact NV.sectionDegree hx C hc ((unroundedSectionTest _ _ _ _ s.ne).mpr
    (fun P _ => by simpa only [Nat.cast_one,one_mul] using s.nn P)) hs

private theorem positiveShift (hx : IsNormal X.S) (hc : Contraction f)
    (hq : ProjectiveOver q) (hp : ProjectiveOver (f ≫ q))
    (ha : Ample q A) (hr : Restricts f A G)
    (hd : Ample f D) (hs : Generated f D) :
    ∃ t : ℝ, Ample (f ≫ q) (D+t • G) := by
  obtain ⟨M,N,hM,hsp⟩ := generatedTwist hx hs
  obtain ⟨J,hJ,hJM⟩ := descendTwist f (𝟙 Y.S) hc.2.2.1 (D := M)
    (by rw [Category.comp_id]; exact hM)
  have hr' : Restricts f J M :=
    ⟨1,fun _ => 1,fun _ => J,fun _ => M,fun _ => hJM,by simp,by simp⟩
  have hda : Ample f (D+N • M) := by
    refine ampleTransfer hc.1 hx hd ?_
    exact ⟨1,fun _ => N,fun _ => M,fun _ => hM,by simp [Nat.cast_smul_eq_nsmul]⟩
  have hcart : Cartier (D+N • M) := by
    intro x
    obtain ⟨s,hx'⟩ := hsp x
    obtain ⟨hu,O,ho,he⟩ := (show GeneratesAt _ 1 s.f x from hx')
    refine ⟨O,s.f⁻¹,ho,inv_ne_zero hu,fun P hP => ?_⟩
    have hi := he P hP
    rw [Nat.cast_one,one_mul] at hi
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    unfold ord at hi
    linarith
  obtain ⟨ε,hε,hopen⟩ := ampleOpen q hq hc.2.1 A ((N : ℝ) • J) ha
    (realSmul (realCartier hJ.1) _)
  let s := ε/2
  have hs' : 0 < s := half_pos hε
  have hb : Ample q (s⁻¹ • A + (-(N : ℝ)) • J) := by
    have h := ampleScale (hopen (-s) (by rw [abs_neg,abs_of_pos hs']; exact half_lt_self hε))
      (inv_pos.mpr hs')
    rwa [smul_add,neg_smul,smul_neg,inv_smul_smul₀ hs'.ne',← neg_smul] at h
  have hh := NV.MovingPlace.ampleAfterBase hp hx hq hc.2.1 hc.1 hc.2.2.1 rfl hb
    (NV.restrictLinear (restrictScale hr s⁻¹) hr' (-(N : ℝ))) hda (nefSpanned hx hp hcart hsp)
  refine ⟨s⁻¹,?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hh
  rwa [show D + (N : ℝ) • M + (s⁻¹ • G + (-(N : ℝ)) • M) = D+s⁻¹ • G by module] at hh

theorem ampleTail (hx : IsNormal X.S) (hc : Contraction f) (hq : ProjectiveOver q)
    (hp : ProjectiveOver (f ≫ q)) (ha : Ample q A) (hr : Restricts f A G)
    (hd : Ample f D) (hD : QCartier D) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, Ample (f ≫ q) (D+b • G) := by
  obtain ⟨m,hm,hmD⟩ := Session3.Models.ampleMultiple (ratOfQC hD) hd
  obtain ⟨n,hn,hgen⟩ := Directed.ample_multiple hx _ hmD
  have hmn : (0 : ℝ) < n*m := mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)
  have hamp : Ample f (n • m • D) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    exact ampleScale hd hmn
  obtain ⟨t,ht⟩ := positiveShift hx hc hq hp ha hr hamp hgen
  have h := ampleScale ht (inv_pos.mpr hmn)
  rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_add,
    inv_smul_smul₀ hmn.ne',smul_smul] at h
  let r := ((n : ℝ)*m)⁻¹*t
  obtain ⟨b₀,hb⟩ := exists_nat_gt r
  refine ⟨b₀,fun b hbb => ?_⟩
  have hpos : 0 < (b : ℝ)-r := sub_pos.mpr (hb.trans_le (Nat.cast_le.mpr hbb))
  have hnef := NV.nefOfRestriction hc.2.1 hx hp hq f rfl
    (nefOfAmple (ampleScale ha hpos)) (restrictScale hr _)
  rw [← Nat.cast_smul_eq_nsmul ℝ,
    show D+(b : ℝ) • G = D+r • G+((b : ℝ)-r) • G by module]
  exact ampleAddNef _ hp hx _ _ h hnef

end BCHM.BPF.Second
end
