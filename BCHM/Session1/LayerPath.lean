module

public import BCHM.Session1.LayerCost
public import BCHM.Session1.LayerCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Real directions through an ample divisor fit inside a finite cone of
integral linear systems with all central coefficients strictly positive. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical Topology
universe u
namespace BCHM.Session1.Loss
open Brunn
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {D H : Divisor X} {r n : ℕ} {E : Fin r → Divisor X}

private lemma ample_weights (ha : Ample π H) (P : Divisor X → Prop)
    (hp : ∀ A, AmpleCartier π A → ∃ m : ℕ, 0 < m ∧ P (m • A)) :
    ∃ (r : ℕ) (E : Fin (r+1) → Divisor X) (u : Fin (r+1) → ℝ),
      (∀ i, P (E i)) ∧ (∀ i, 0 < u i) ∧ mix E u = H := by
  obtain ⟨r,c,B,hb,rfl⟩ := ha
  choose m hm hm' using fun i => hp _ (hb i).2
  refine ⟨r,fun i => m i • B i,fun i => c i / m i,hm',
    fun i => div_pos (hb i).1 (by exact_mod_cast hm i),?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_mul_cancel₀ _ (by exact_mod_cast (hm i).ne')]

theorem ample_direction (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hh : IntegralAmple π H)
    (hd : RCartier D) (P : Divisor X → Prop)
    (hp : ∀ A, AmpleCartier π A → ∃ m : ℕ, 0 < m ∧ P (m • A)) :
    ∃ (r : ℕ) (E : Fin (r+1) → Divisor X) (u v : Fin (r+1) → ℝ),
      (∀ i, P (E i)) ∧ (∀ i, 0 < u i) ∧ mix E u = H ∧ mix E v = D := by
  have ht := perturb hx hu hh hd
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg
  obtain ⟨t,⟨ha,hb⟩,ht'⟩ := (((ht.and (hn.eventually ht)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
  have hpos : 0 < t := ht'
  obtain ⟨p,A,a,hA,ha',he⟩ := ample_weights ha P hp
  obtain ⟨q,B,b,hB,hb',hf⟩ := ample_weights hb P hp
  let E := Fin.append (m := p+1) (n := q+1) A B
  let w := fun (x y : ℝ) => Fin.append (m := p+1) (n := q+1) (x • a) (y • b)
  have hw (x y : ℝ) : mix E (w x y) = x • (H+t • D) + y • (H+ -t • D) := by
    rw [← he,← hf,← mix_scale,← mix_scale]
    unfold mix E w
    rw [Fin.sum_univ_add (a := p+1) (b := q+1)]
    simp only [Fin.append_left,Fin.append_right]
  refine ⟨p+1+q,E,w (1/2) (1/2),w (1/(2*t)) (-(1/(2*t))),?_,?_,?_,?_⟩
  · intro i
    induction i using Fin.addCases (m := p+1) (n := q+1) with
    | left j => simpa only [E,Fin.append_left] using hA j
    | right j => simpa only [E,Fin.append_right] using hB j
  · intro i
    induction i using Fin.addCases (m := p+1) (n := q+1) with
    | left j => simpa only [w,Fin.append_left,Pi.smul_apply,smul_eq_mul] using mul_pos (show (0:ℝ) < 1/2 by norm_num) (ha' j)
    | right j => simpa only [w,Fin.append_right,Pi.smul_apply,smul_eq_mul] using mul_pos (show (0:ℝ) < 1/2 by norm_num) (hb' j)
  · rw [hw,smul_add,smul_add,add_add_add_comm,← add_smul,smul_smul,smul_smul,← add_smul,
      show (1:ℝ)/2+1/2 = 1 by norm_num,show 1/2*t+1/2* -t = 0 by ring,one_smul,zero_smul,add_zero]
  · rw [hw,smul_add,smul_add,add_add_add_comm,← add_smul,smul_smul,smul_smul,← add_smul,
      add_neg_cancel,zero_smul,zero_add,show 1/(2*t)*t+ -(1/(2*t))* -t = 1 by field_simp <;> ring,one_smul]

end BCHM.Session1.Loss
end
