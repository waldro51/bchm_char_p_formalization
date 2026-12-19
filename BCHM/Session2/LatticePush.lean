module

public import BCHM.Session2.LatticePowers
public import BCHM.Session2.LatticeIdeal
public import BCHM.Session2.TraceOperator
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-! Restriction of scalars along Frobenius in a rational basis.
The lattice representing the direct image is coherent by the affine
finite generation of the ring over its Frobenius powers. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Frobenius
open Lattice

structure Coordinates (F : Type u) [Field F] (q r : ℕ) where
  val : (Fin r → F) →+ F
  bij : Function.Bijective val
  mul : ∀ s v, val (s • v) = s^q * val v

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {p n r : ℕ}
  [CharP k p] [Fact p.Prime]
attribute [local instance] Variety.scalars

theorem coordinates (K : Frame X n) (p : ℕ) [CharP k p] [Fact p.Prime] (e : ℕ) :
    ∃ r, Nonempty (Coordinates X.F (p^e) r) := by
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p
    (Fact.out : p.Prime).ne_zero
  obtain ⟨z,a,ha⟩ := chooseCoordinates K
  have h := fullCoordinates (p := p) K z a ha e
  let d := Fintype.equivFin (Fin n → Fin (p^e))
  let u : (Fin (Fintype.card (Fin n → Fin (p^e))) → X.F) →+ X.F := {
    toFun b := evaluate z (p^e) (b ∘ d)
    map_zero' := by
      have hq := pow_pos (Fact.out : p.Prime).pos e
      simp [evaluate,zero_pow hq.ne']
    map_add' := fun b c => by
      simp only [Function.comp_apply,Pi.add_apply,evaluate,add_pow_char_pow,add_mul,
        Finset.sum_add_distrib] }
  refine ⟨_,⟨u,⟨fun b c he => ?_,fun f => ?_⟩,fun s v => ?_⟩⟩
  · exact funext fun i => by simpa using congrFun (h.1 he) (d.symm i)
  · obtain ⟨c,rfl⟩ := h.2 f
    exact ⟨c ∘ d.symm,by change evaluate _ _ (_ ∘ d) = _; simp [Function.comp_def]⟩
  · change evaluate z (p^e) ((s • v) ∘ d) = _ * evaluate z (p^e) (v ∘ d)
    simp only [evaluate,Function.comp_apply,Pi.smul_apply,smul_eq_mul,mul_pow,
      Finset.mul_sum,mul_assoc]

namespace Coordinates
variable {e : ℕ} (B : Coordinates X.F (p^e) r)

theorem finite (M : Lattice X 1) (x : X.S) :
    ∃ (U : X.S.Opens) (m : ℕ) (b : Fin m → Fin r → X.F), x ∈ U ∧
    ∀ y ∈ U, ∀ z : Fin r → X.F, (fun _ : Fin 1 => B.val z) ∈ M.stalk y ↔
      ∃ c : Fin m → X.F, (∀ i, Reg y (c i)) ∧ z = ∑ i, c i • b i := by
  obtain ⟨V,l,v,hx,hv⟩ := M.finite x
  obtain ⟨U,hu,hx',hs⟩ := exists_isAffineOpen_mem_and_subset hx
  have : Nonempty U := ⟨⟨x,hx'⟩⟩
  obtain ⟨m,g,hg⟩ := regularPowers hu p e
  let d := Fintype.equivFin (Fin l × Fin m)
  choose b hb using fun t : Fin l × Fin m => B.bij.2 (g t.2 * v t.1 0)
  have he (c : Fin (Fintype.card (Fin l × Fin m)) → X.F) :
      B.val (∑ i, c i • b (d.symm i)) =
      ∑ i, ∑ j, (c (d (i,j)))^(p^e) * (g j * v i 0) := by
    rw [map_sum,← d.sum_comp,Fintype.sum_prod_type]
    simp only [B.mul,Equiv.symm_apply_apply,hb]
  refine ⟨U,_,b ∘ d.symm,hx',fun y hy z => ?_⟩
  rw [hv y (hs hy)]
  constructor
  · rintro ⟨a,ha,hz⟩
    choose c hc h' using fun i => (hg y hy).2 _ (ha i)
    refine ⟨fun t => c (d.symm t).1 (d.symm t).2,fun _ => hc _ _,B.bij.1 ?_⟩
    rw [Function.comp_def,he]
    have hz' := congrFun hz 0
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hz'
    simp only [hz',h',Finset.sum_mul,mul_assoc,Equiv.symm_apply_apply]
  · rintro ⟨c,hc,rfl⟩
    refine ⟨fun i => ∑ j, c (d (i,j))^(p^e)*g j,fun i =>
      (ringAt y).sum_mem (fun j _ => (ringAt y).mul_mem ((ringAt y).pow_mem (hc _) _)
        ((hg y hy).1 _)),?_⟩
    funext t
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    simp only [Function.comp_apply,he,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_mul,mul_assoc]

def push (M : Lattice X 1) : Lattice X r where
  stalk x := {z | (fun _ => B.val z) ∈ M.stalk x}
  finite := B.finite M

def traceMap (K : Frame X n) : (Fin r → X.F) →ₗ[X.F] (Fin 1 → X.F) where
  toFun v _ := operator K p e (B.val v)
  map_add' v w := by funext i; simp only [map_add,Pi.add_apply]
  map_smul' s v := by funext i; simp only [B.mul,operator_mul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]

theorem push_twist (hx : IsNormal X.S) {I : X.S.IdealSheafData}
    {N D : Divisor X} (hn : Cartier N) (hd : Cartier D) (x : X.S) (v : Fin r → X.F) :
    Twist (B.push ((ideal I).twist hx N hn)) D x v ↔
      ProductAt I (N+(p^e) • D) x (B.val v) := by
  obtain ⟨s,hs⟩ := eqnAt hd x
  obtain ⟨t,ht⟩ := eqnAt hn x
  rw [twist_iff _ hx hs]
  change Twist (ideal I) N x (fun _ => B.val (s • v)) ↔ _
  rw [ideal_twist hx hn,product_iff hx ht,product_iff hx (eqnAdd ht (eqnPow hs _)),
    B.mul,mul_assoc]

end Coordinates
end BCHM.Comparison.Frobenius
end
