module

public import BCHM.Session2.LatticeCut
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! A finite direct sum of lattices and the multiplication map attached
to a generating family of a Cartier divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
variable {k : Type u} [Field k] {X : Variety k} {r m l : ℕ}
  {D H : Divisor X} {x : X.S}

def row {F : Type u} {l r : ℕ} (i : Fin l) (v : Fin (l*r) → F) (a : Fin r) :=
  v (finProdFinEquiv (i,a))

def place {F : Type u} [Zero F] (i : Fin l) (v : Fin r → F) (a : Fin (l*r)) :=
  if (finProdFinEquiv.symm a).1 = i then v (finProdFinEquiv.symm a).2 else 0

theorem row_smul {F : Type u} [Field F] (i : Fin l) (s : F) (v : Fin (l*r) → F) :
    row i (s • v) = s • (row i v : Fin r → F) := rfl

theorem row_place {F : Type u} [Zero F] (i j : Fin l) (v : Fin r → F) :
    (row i (place j v) : Fin r → F) = if i = j then v else 0 := by
  funext a
  simp only [row,place,Equiv.symm_apply_apply]
  split <;> rfl

private theorem row_expand {F : Type u} [Field F] (b : Fin m → Fin r → F)
    (c : Fin (l*m) → F) (i : Fin l) :
    (row i (∑ a : Fin (l*m), c a • place (finProdFinEquiv.symm a).1
      (b (finProdFinEquiv.symm a).2)) : Fin r → F) =
        ∑ j : Fin m, c (finProdFinEquiv (i,j)) • b j := by
  funext t
  rw [← finProdFinEquiv.sum_comp (fun a : Fin (l*m) => c a •
    place (finProdFinEquiv.symm a).1 (b (finProdFinEquiv.symm a).2)),
    Fintype.sum_prod_type]
  simp only [row,Finset.sum_apply,Pi.smul_apply,place,Equiv.symm_apply_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

variable (M : Lattice X r)

def copies (l : ℕ) : Lattice X (l*r) where
  stalk x := {z | ∀ i : Fin l, row i z ∈ M.stalk x}
  finite := by
    intro x
    obtain ⟨U,m,b,hx,hb⟩ := M.finite x
    let v (a : Fin (l*m)) := place (finProdFinEquiv.symm a).1 (b (finProdFinEquiv.symm a).2)
    refine ⟨U,l*m,v,hx,fun y hy z => ?_⟩
    constructor
    · intro hz
      choose c hc he using fun i : Fin l => (hb y hy _).mp (hz i)
      let d (a : Fin (l*m)) := c (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
      refine ⟨d,fun _ => hc _ _,?_⟩
      funext t
      obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := l) (n := r)).surjective t
      change row i z j = row i (∑ a, d a • v a) j
      rw [he]
      exact congrFun (by simpa only [d,v,Equiv.symm_apply_apply] using (row_expand b d i).symm) j
    · rintro ⟨c,hc,rfl⟩ i
      exact (hb _ hy _).mpr ⟨fun j => c (finProdFinEquiv (i,j)),fun _ => hc _,row_expand b c i⟩

def combine (r : ℕ) (s : Fin l → X.F) :
    (Fin (l*r) → X.F) →ₗ[X.F] (Fin r → X.F) where
  toFun v := ∑ i, s i • row i v
  map_add' a b := by
    have h (i : Fin l) : row i (a+b) = (row i a : Fin r → X.F) + row i b := rfl
    simp only [h,smul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    rw [RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [row_smul,smul_comm (s i) c]

theorem twist_copies (hx : IsNormal X.S) (hc : Cartier D) (v : Fin (l*r) → X.F) :
    Twist (M.copies l) D x v ↔ ∀ i : Fin l, Twist M D x (row i v) := by
  obtain ⟨t,ht⟩ := eqnAt hc x
  simp only [twist_iff _ hx ht]
  rfl

theorem multiplication (hx : IsNormal X.S) (hc : Cartier D) (s : Fin l → X.F)
    (hs : ∀ y : X.S, ∃ i, GeneratesAt H 1 (s i) y)
    (hz : H1Zero ((M.copies l).cut (LinearMap.ker (combine r s))) D)
    (f : Fin r → X.F) (hf : ∀ y, Twist M (D+H) y f) :
    ∃ w : Fin l → Fin r → X.F, (∀ i y, Twist M D y (w i)) ∧ f = ∑ i, s i • w i := by
  have hl (x : X.S) : ∃ z, Twist (M.copies l) D x z ∧ combine r s z = f := by
    obtain ⟨i,hi⟩ := hs x
    obtain ⟨t,ht⟩ := eqnAt hc x
    refine ⟨place i ((s i)⁻¹ • f),(M.twist_copies hx hc _).mpr (fun j => ?_),?_⟩
    · rw [row_place,M.twist_iff hx ht]
      split
      · rw [smul_smul]
        exact (M.twist_iff hx (eqnAdd ht (eqnGen hi))).mp (hf x)
      rw [smul_zero]
      exact M.zero _
    · change ∑ j, s j • (row j (place i ((s i)⁻¹ • f)) : Fin r → X.F) = f
      rw [Finset.sum_eq_single i]
      · rw [row_place,ite_eq_left rfl,smul_inv_smul₀ hi.1]
      · intro j _ hn
        rw [row_place,ite_eq_right hn,smul_zero]
      · simp
  obtain ⟨z,hz',he⟩ := (M.copies l).lift hx hc _ hz f hl
  exact ⟨fun i => row i z,fun i y => (M.twist_copies hx hc z).mp (hz' y) i,he.symm⟩

end BCHM.Comparison.Lattice
end
