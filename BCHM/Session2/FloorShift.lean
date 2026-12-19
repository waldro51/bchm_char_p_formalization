module
public import BCHM.Session2.GraphShift
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Signed shifts on a comparison target. The principal correction is
compatible with tensor powers. Uniqueness identifies each signed shift,
so a single conductor works for all integer pairs of weights. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {n p : ℕ} {A : Setup k n} {T : Target A}
  {J J' : Divisor A.X} {G G' : Divisor T.T}

theorem Corresponds.zero (T : Target A) : Corresponds T 0 0 :=
  ⟨1,1,1,one_pos,by rw [one_smul]; exact principalUnit,restrictUnit _,
    by rw [one_smul,map_one]; exact principalUnit⟩

theorem Corresponds.add (h : Corresponds T J G) (h' : Corresponds T J' G') :
    Corresponds T (J+J') (G+G') := by
  simpa only [zero_sub,sub_neg_eq_add] using h.sub ((Corresponds.zero T).sub h')

theorem Corresponds.nat (h : Corresponds T J G) (i : ℕ) :
    Corresponds T (i • J) (i • G) := by
  induction i with
  | zero => simp only [zero_smul]; exact Corresponds.zero T
  | succ i ih => simpa only [succ_nsmul] using ih.add h

theorem Corresponds.int (h : Corresponds T J G) (i : ℤ) :
    Corresponds T (i • J) (i • G) := by
  cases i with
  | ofNat i => simpa using h.nat i
  | negSucc i =>
    rw [Int.negSucc_eq,← Nat.cast_succ,neg_smul,neg_smul,natCast_zsmul,natCast_zsmul]
    simpa only [zero_sub] using (Corresponds.zero T).sub (h.nat (i+1))

theorem Corresponds.ofPrincipal {f : A.X.F} {s : A.S.F}
    (hf : Principal J f) (hs : RestrictsFunction A.ν.ι f s)
    (he : Principal G (T.transport s)) : Corresponds T J G :=
  ⟨1,f,s,one_pos,by rwa [one_smul],hs,by rwa [one_smul]⟩

theorem Corresponds.shift {a : ℚ}
    (h : Corresponds T (J-(a:ℝ) • A.P) (G-(a:ℝ) • T.H)) (hz : J A.L = 0) :
    Shifted T J a G := by
  obtain ⟨m,f,_,hm,hf,_⟩ := id h
  have hc : QPrincipal (J-(a:ℝ) • A.P) := ⟨m,f,hm,hf⟩
  obtain ⟨U,hu⟩ := shiftExists T J a hz hc
  have he := h.unique (corresponding hu)
  rwa [sub_left_inj.mp he]

theorem Corresponds.rewrite (h : Corresponds T J G) (hJ : J = J') (hG : G = G') :
    Corresponds T J' G' := by rwa [← hJ,← hG]

namespace FloorShift

theorem scaled (T : Target A) {G : Divisor T.T} (D : Shift A) (h : Shifted T D.J D.θ G) (j : ℤ) :
    Shifted T (j • D.J) ((j:ℚ)*D.θ) (j • G) := by
  refine Corresponds.shift ?_ (by simp [D.avoids])
  have ht := (corresponding h).int j
  simpa only [Rat.cast_mul,Rat.cast_intCast,smul_sub,mul_smul,Int.cast_smul_eq_zsmul] using ht

theorem allWeights (T : Target A) {G : Divisor T.T} (hc : FullComparison p T)
    (D : Shift A) (h : Shifted T D.J D.θ G) {B : Divisor A.X} {c : ℚ} {Λ : Divisor T.T}
    (hb : ComparedBoundary T B c Λ) :
    (∀ i j : ℤ, FractionBound (i • T.H+j • G) Λ) ∧
    ∃ (I : T.T.S.IdealSheafData) (N : ℕ),
      (∀ x ∈ I.support, 2 ≤ Order.coheight x) ∧
      (∀ x, Splits p T.K Λ x → x ∉ I.support) ∧
      ∀ i j : ℤ, Restricted T (j • D.J) i ⊆ Sections (i • T.H+j • G) ∧
        ((N : ℚ) ≤ (i : ℚ) + (j : ℚ)*D.θ →
          IdealSections I (i • T.H+j • G) ⊆ Restricted T (j • D.J) i) := by
  constructor
  · intro i j
    have hg := scaled T D h j
    let U : Shift A := ⟨j • D.J, (j:ℚ)*D.θ, fun P => by
      obtain ⟨a,ha⟩ := D.integral P
      exact ⟨j*a,by simp [ha,zsmul_eq_mul]⟩,by simp [D.avoids],by
        obtain ⟨m,f,_,hm,hf,_⟩ := corresponding hg
        exact ⟨m,f,hm,hf⟩⟩
    obtain ⟨L,hl,_,hf,_⟩ := hc.2.1 U
    rw [← shiftedUnique hl hg]
    exact hf _ _ _ hb i
  obtain ⟨I,N,hi,hs,hm⟩ := hc.2.2 1 (fun _ => D)
  refine ⟨I,N,hi,hs _ _ _ hb,fun i j => ?_⟩
  have h' := hm (fun _ => j) i
  simp only [Fin.sum_univ_one] at h'
  exact (h' _ (scaled T D h j)).symm

theorem slopeEquation {X : Variety k} (P Q : Divisor X) (a : ℚ) (d : ℕ) (l : ℤ)
    (hd : 0 < d) (he : a = (l:ℚ)/d) :
    d • (Q - ((-a:ℚ):ℝ) • P) = d • Q + l • P := by
  have ht : (d:ℝ) * (a:ℝ) = (l:ℝ) := by
    rw [he]; push_cast; field_simp
  rw [Rat.cast_neg,neg_smul,sub_neg_eq_add,smul_add,← Nat.cast_smul_eq_nsmul ℝ d ((a:ℝ) • P),
    smul_smul,ht,Int.cast_smul_eq_zsmul]

theorem zShift {Q : Divisor A.X} {f : A.X.F} (a : ℚ) (d : ℕ) (l : ℤ)
    (hd : 0 < d) (he : a = (l:ℚ)/d) (hz : Q A.L = 0)
    (hf : Principal (d • Q + l • A.P) f) (hg : Shifted T Q (-a) G) :
    ∃ s : A.S.F, RestrictsFunction A.ν.ι f s ∧
      Principal (d • G+l • T.H) (T.transport s) := by
  obtain ⟨s,hs,hs0⟩ := restrictUnitOrder A _ (by simp [hz,A.Pavoids]) _ hf
  have h := (corresponding hg).nat d
  rw [slopeEquation A.P Q a d l hd he,slopeEquation T.H G a d l hd he] at h
  exact ⟨_,hs,h.equation hf hs hs0⟩

end FloorShift
end BCHM.Comparison
end
