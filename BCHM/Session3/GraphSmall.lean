module
public import BCHM.Session3.ZeroSlopes
import BCHM.Session3.AmpleModels
import BCHM.Session2.ResolutionStalk
import BCHM.Session4.ExPullback
import BCHM.Resolution
import BCHM.Numerical
import Mathlib.Tactic.Linarith

/-! The positive small endpoint of a graph program. Relative rank on the
source suffices. On the target, evaluate an arbitrary divisor by transporting
it back to the source and applying the same degree test. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session4 Session3.Zero
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W : Variety k}
  {K B : Divisor X} {S : Prime X}

private theorem positive_transform (a : Modification X W) (hx : IsNormal X.S)
    (hf : QFactorial X) (hr : RankOne a.f) (φ : BirationalContraction a.f)
    (hs : SmallMap φ) (hy : QFactorial φ.Y)
    {D : Divisor X} {H' D' : Divisor φ.Y}
    (hD : Ample a.f (-D)) (hS : Ample a.f (-S.divisor))
    {m : ℝ} (hm : 0 < m) (ht : TransformsTo φ D D')
    (hh : TransformsTo φ (m • S.divisor) H') (hn : Nef φ.ρ H') : Ample φ.ρ D' := by
  let H := m • S.divisor
  obtain ⟨C,_,hneg,hzero⟩ := negative_test a hx hf hr
  have rc := realCartierOfFactorial hf
  have rc' := realCartierOfFactorial hy
  have hd : degree C H < 0 := by
    rw [degree_smul hx C (rc _) m]
    exact mul_neg_of_pos_of_neg hm (hneg _ hS)
  apply (ampleConeCriterion φ.ρ φ.projective φ.normal D' (rc' _)).mpr
  intro α ha hne
  have hα0 : α 0 = 0 := by
    have h := cone_linear φ.normal (rc' 0) (rc' 0) 1 ha
    rw [smul_zero,zero_add,one_mul] at h
    linarith
  have formula (G : Divisor X) (G' : Divisor φ.Y) (hg : TransformsTo φ G G') :
      α G' = degree C G / degree C H * α H' := by
    let t := degree C G / degree C H
    have hG : NumEq a.f G (t • H) := by
      have h0 : degree C (G-t • H) = 0 := by
        unfold t
        rw [degreeSub hx C (rc _) (rc _),degree_smul hx C (rc H),div_mul_cancel₀ _ hd.ne,sub_self]
      simpa only [NumEq,sub_zero] using hzero _ h0
    have ht' : TransformsTo φ (t • H) (t • H') := by
      intro E P Q hp hq
      rw [Finsupp.smul_apply,Finsupp.smul_apply,hh E P Q hp hq]
    have hnum := (smallNumerical a.f a.projective hx φ hs hf hy _ _ _ _ hg ht').1.mp hG
    rw [cone_eq (rc' _) (rc' _) (fun _ hv => degree_eq φ.normal (rc' _) (rc' _) hnum hv) ha]
    simpa only [zero_add,hα0] using cone_linear φ.normal (rc' 0) (rc' H') t ha
  have hpos : 0 < α H' := by
    have hn' := cone_nonneg (rc' _) ((nefCurveCriterion _ φ.projective φ.normal _ (rc' _)).mp hn) ha
    apply lt_of_le_of_ne hn'
    intro e
    apply hne
    let ψ : BirationalContraction φ.ρ :=
      ⟨X,hx,a.f,a.projective,φ.W,φ.normalW,φ.b,φ.a,φ.overBase.symm,hs⟩
    funext G'
    obtain ⟨G,hG,_⟩ := transformUnique φ.normal ψ G'
    rw [formula G G' (fun E P Q hp hq => (hG E Q P hq hp).symm),← e,mul_zero]
    rfl
  rw [formula D D' ht]
  exact mul_pos (div_pos_of_neg_of_neg (hneg _ hD) hd) hpos

theorem flip_of_nef_polarization (a : Modification X W) (h : NegativeFloor a K S B)
    (b : Modification Y W) (hy : IsNormal Y.S) (hf : QFactorial Y) (hb : Small b)
    {H : Divisor Y} {L : Divisor W} {m : ℝ} (hm : 0 < m)
    (hp : PushesTo a (m • S.divisor) L) (hp' : PushesTo b H L) (hn : Nef b.f H) :
    FlipExists a K (S.divisor+B) := by
  obtain ⟨hX,hplt,_,_,_,ha,hc,hr,hS,hD⟩ := h
  have hw := hc.2.1
  have hx := hplt.1.2.1.1
  obtain ⟨T,c,d,ht,he⟩ := commonModel hw a b
  have hne (E : Prime T) (h : Order.coheight (d.f E.val) = 1) : Order.coheight (c.f E.val) = 1 := by
    apply Resolution.coheight_one a hw
    change Order.coheight ((c.f ≫ a.f) E.val) = 1
    rw [he]
    exact hb ⟨_,h⟩
  let φ : BirationalContraction a.f := ⟨Y,hy,b.f,b.projective,T,ht,c,d,he,hne⟩
  have hs : SmallMap φ := by
    intro E hv
    apply Resolution.coheight_one b hw
    change Order.coheight ((d.f ≫ b.f) E.val) = 1
    rw [← he]
    exact ha ⟨_,hv⟩
  have hh : TransformsTo φ (m • S.divisor) H := by
    intro E P Q hP hQ
    let R : Prime W := ⟨_,hb Q⟩
    have he' : a.f P.val = R.val := by
      change c.f E.val = P.val at hP
      change d.f E.val = Q.val at hQ
      change a.f P.val = b.f Q.val
      rw [← hP,← hQ]
      exact congrArg (fun g : T.S ⟶ W.S => g E.val) he
    exact (hp' R Q rfl).trans (hp R P he').symm
  obtain ⟨D,htr,_⟩ := transformUnique hx φ (K+(S.divisor+B))
  rw [add_assoc] at hD
  exact ⟨φ,b,D,rfl,hb,Session3.Models.contractionOfModification b hw,hf,htr,
    positive_transform a hx hX hr φ hs hf hD hS hm htr hh hn⟩

end BCHM.Graphs
end
