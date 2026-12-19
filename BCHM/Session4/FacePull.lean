module

public import BCHM.Session4.QuotientTwist
public import BCHM.Session4.StageLineCompare
public import BCHM.Session5.MovAbsolute
import BCHM.Session1.BBRestriction
import BCHM.Session5.DesGenerated
import BCHM.Session5.DesProper
import BCHM.Session4.Generation
import BCHM.Session5.Principal
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 NV
variable {k : Type u} [Field k] {X Y Z U : Variety k}
    {f : X.S ⟶ Y.S} {q : Y.S ⟶ U.S} {D G : Divisor X} {P H : Divisor Y}

theorem QPull.multiple (h : QPull f D P) (m : ℕ) : QPull f (m • D) (m • P) := by
  obtain ⟨n,hn,hr⟩ := h.exact
  apply QPull.ofExact hn
  rw [smul_comm n m P,smul_comm n m D]
  exact restrict_nat hr _

theorem QPull.difference (hd : QPull f D P) (hg : QPull f G H) :
    QPull f (D-G) (P-H) := by
  obtain ⟨m,hm,hd⟩ := hd.exact
  obtain ⟨n,hn,hg⟩ := hg.exact
  apply QPull.ofExact (mul_pos hm hn)
  rw [smul_sub,mul_smul,mul_smul,smul_sub,mul_smul,mul_smul,
    smul_comm m n P,smul_comm m n D,sub_eq_add_neg,sub_eq_add_neg]
  exact restrict_add (restrict_nat hd n) (restrict_neg (restrict_nat hg m))

theorem QPull.asReal (h : QPull f D P) : Restricts f P D := by
  obtain ⟨m,hm,hr⟩ := h.exact
  refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => m • P,fun _ => m • D,fun _ => hr,?_,?_⟩ <;>
    rw [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]

theorem QPull.intermediate {i : X.S ⟶ Z.S} {j : Z.S ⟶ Y.S}
    (hy : IsNormal Y.S) (he : i ≫ j = f) (h : QPull f D P) :
    ∃ B : Divisor Z, QPull j B P ∧ QPull i D B := by
  obtain ⟨m,hm,hr⟩ := h.exact
  obtain ⟨A,hA⟩ := restrictCartier_exists hy j hr.1
  let B := (m : ℝ)⁻¹ • A
  have hb : m • B = A := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm.ne') _
  refine ⟨B,QPull.ofExact hm ?_,QPull.ofExact hm ?_⟩
  · rwa [hb]
  · rw [hb]
    exact restrictCartierThrough hy hA (by rwa [he])

theorem QPull.pullSemi (hf : Contraction f) (hx : IsNormal X.S)
    (h : QPull f D P) (hs : SemiampleQ q P) : SemiampleQ (f ≫ q) D := by
  obtain ⟨n,hn,hr⟩ := h.exact
  obtain ⟨m,hm,hg⟩ := hs
  have hp : Generated q (m • n • P) := by rw [smul_comm]; exact generatedNat hg _
  obtain ⟨A,_,ha⟩ := properCartierExists hf.2.2.1 hf.2.1 hp.1
  have hh := MovingPlace.generatedSurjective hf.2.2.1 hf.2.1 hp ha
  have hd := restrict_add (restrict_nat hr m)
    (restrict_neg (properRestricts hf.2.2.1 hf.2.1 ha hp.1))
  rw [← sub_eq_add_neg,sub_self,← sub_eq_add_neg] at hd
  obtain ⟨t,ht⟩ := restrict_principal hf.2.1 hd
  have ht' := (generatedTwist hx (Session5.principalTwist ht (f ≫ q))).1
  exact ⟨m*n,mul_pos hm hn,by rw [mul_smul]; simpa using generatedAdd ht' hh⟩

theorem SemiOn.multiple {π : X.S ⟶ U.S} {E : Set X.S} (hx : IsNormal X.S)
    (h : SemiOn π D E) (m : ℕ) : SemiOn π (m • D) E := by
  obtain ⟨r,A,T,j,hr,hA,hi,ht,hj,n,hn,hgen⟩ := h
  have hc : Cartier (r • D) := by
    obtain ⟨a,ha,_⟩ := hA
    intro x
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup A.V from A.cover.symm ▸ (Opens.mem_top _))
    exact ⟨A.V i,a i,hi,ha i⟩
  have hc' : Cartier (m • r • D) := by
    induction m with
    | zero => rw [zero_smul]; exact (restrict_zero (𝟙 X.S)).1
    | succ m ih => rw [succ_nsmul]; exact cartier_add ih hc
  obtain ⟨B,hB⟩ := lineOfCartier hx hc'
  have hB' : Presents B ((m*r) • D) := by rwa [mul_smul]
  exact ⟨r,B,T,j,hr,by rwa [smul_comm],hi,ht,hj,r*n,mul_pos hr hn,
    fun V => generatesAcrossPresentations hx hA hB' (hgen V)⟩

end BCHM.BPF
end
