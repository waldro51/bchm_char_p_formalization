module

public import BCHM.Session4.StageLineCompare
public import BCHM.Session4.PowerGlue
public import BCHM.Session4.PullLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X : Variety k} {S T : Scheme.{u}}
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

structure BranchComparison (P Q : Line S) where
  q : ∀ (j : Q.I) (i : P.I), Γ(S,Q.V j ⊓ P.V i)ˣ
  source (j : Q.I) (i l : P.I) (y : S) (hj : y ∈ Q.V j) (hi : y ∈ P.V i) (hl : y ∈ P.V l) :
    S.presheaf.germ (P.V i ⊓ P.V l) y ⟨hi,hl⟩ (P.u i l).val *
      S.presheaf.germ (Q.V j ⊓ P.V i) y ⟨hj,hi⟩ (q j i).val =
    S.presheaf.germ (Q.V j ⊓ P.V l) y ⟨hj,hl⟩ (q j l).val
  target (j l : Q.I) (i : P.I) (y : S) (hj : y ∈ Q.V j) (hl : y ∈ Q.V l) (hi : y ∈ P.V i) :
    S.presheaf.germ (Q.V j ⊓ P.V i) y ⟨hj,hi⟩ (q j i).val =
    S.presheaf.germ (Q.V j ⊓ Q.V l) y ⟨hj,hl⟩ (Q.u j l).val *
      S.presheaf.germ (Q.V l ⊓ P.V i) y ⟨hl,hi⟩ (q l i).val

namespace BranchComparison
variable {P Q : Line S}
def ratio (C : BranchComparison P Q) (j : Q.I) (i : P.I) (y : S)
    (hj : y ∈ Q.V j) (hi : y ∈ P.V i) : S.presheaf.stalk y :=
  S.presheaf.germ (Q.V j ⊓ P.V i) y ⟨hj,hi⟩ (C.q j i).val

theorem ratio_unit (C : BranchComparison P Q) (j : Q.I) (i : P.I) (y : S)
    (hj : y ∈ Q.V j) (hi : y ∈ P.V i) : IsUnit (C.ratio j i y hj hi) :=
  (C.q j i).isUnit.map (S.presheaf.germ (Q.V j ⊓ P.V i) y ⟨hj,hi⟩).hom

theorem common (hx : IsNormal X.S) {D : Divisor X} {P Q : Line X.S}
    (hP : Presents P D) (hQ : Presents Q D) :
    ∃ (C : BranchComparison P Q) (E : BranchComparison Q P),
      ∀ (j : Q.I) (i : P.I) (y : X.S) (hj : y ∈ Q.V j) (hi : y ∈ P.V i),
        C.ratio j i y hj hi * E.ratio i j y hi hj = 1 := by
  have build {A B : Line X.S} {f : A.I → X.F} {e : B.I → X.F}
      (hf : ∀ i, EquationOn D (A.V i) (f i))
      (he : ∀ j, EquationOn D (B.V j) (e j))
      (hu : ∀ i l, ∀ [Nonempty (A.V i ⊓ A.V l : X.S.Opens)],
        X.S.germToFunctionField _ (A.u i l).val = f i / f l)
      (hv : ∀ j l, ∀ [Nonempty (B.V j ⊓ B.V l : X.S.Opens)],
        X.S.germToFunctionField _ (B.u j l).val = e j / e l) :
      ∃ C : BranchComparison A B, ∀ j i, ∀ [Nonempty (B.V j ⊓ A.V i : X.S.Opens)],
        X.S.germToFunctionField _ (C.q j i).val = e j / f i := by
    choose q hq using fun j i => quotientUnit hx (he j) (hf i)
    refine ⟨⟨q,?_,?_⟩,hq⟩
    · intro j i l y hj hi hl
      have : Nonempty (A.V i ⊓ A.V l : X.S.Opens) := ⟨⟨y,hi,hl⟩⟩
      have : Nonempty (B.V j ⊓ A.V i : X.S.Opens) := ⟨⟨y,hj,hi⟩⟩
      have : Nonempty (B.V j ⊓ A.V l : X.S.Opens) := ⟨⟨y,hj,hl⟩⟩
      apply IsFractionRing.injective (X.S.presheaf.stalk y) X.F
      simp only [map_mul,Scheme.algebraMap_germ_eq_germToFunctionField,hq j i,hq j l,hu i l]
      field_simp [(hf i).1,(hf l).1]
    · intro j l i y hj hl hi
      have : Nonempty (B.V j ⊓ B.V l : X.S.Opens) := ⟨⟨y,hj,hl⟩⟩
      have : Nonempty (B.V j ⊓ A.V i : X.S.Opens) := ⟨⟨y,hj,hi⟩⟩
      have : Nonempty (B.V l ⊓ A.V i : X.S.Opens) := ⟨⟨y,hl,hi⟩⟩
      apply IsFractionRing.injective (X.S.presheaf.stalk y) X.F
      simp only [map_mul,Scheme.algebraMap_germ_eq_germToFunctionField,hq j i,hq l i,hv j l]
      field_simp [(he l).1,(hf i).1]
  obtain ⟨f,hf,hu⟩ := hP
  obtain ⟨e,he,hv⟩ := hQ
  obtain ⟨C,hC⟩ := build (A := P) (B := Q) hf he hu hv
  obtain ⟨E,hE⟩ := build (A := Q) (B := P) he hf hv hu
  refine ⟨C,E,fun j i y hj hi => ?_⟩
  have : Nonempty (Q.V j ⊓ P.V i : X.S.Opens) := ⟨⟨y,hj,hi⟩⟩
  have : Nonempty (P.V i ⊓ Q.V j : X.S.Opens) := ⟨⟨y,hi,hj⟩⟩
  apply IsFractionRing.injective (X.S.presheaf.stalk y) X.F
  simp only [ratio,map_mul,map_one,Scheme.algebraMap_germ_eq_germToFunctionField,hC j i,hE i j]
  field_simp [(hf i).1,(he j).1]

theorem chart (A : Line S) (x : S) : ∃ i, x ∈ A.V i := by
  have h : x ∈ iSup A.V := by rw [A.cover]; trivial
  exact Opens.mem_iSup.mp h

theorem transfer (C : BranchComparison P Q) {g : T ⟶ S} {n : ℕ}
    {s : ∀ i, Γ(T,P.window g i)} (hs : P.Matches g n s) :
    ∃ t : ∀ j, Γ(T,Q.window g j), Q.Matches g n t ∧
      ∀ (j : Q.I) (i : P.I) (y : T) (hj : g y ∈ Q.V j) (hi : g y ∈ P.V i),
        T.presheaf.germ (Q.window g j) y ⟨trivial,hj⟩ (t j) =
          T.presheaf.germ (P.window g i) y ⟨trivial,hi⟩ (s i) * g.stalkMap y (C.ratio j i (g y) hj hi)^n := by
  let V (j : Q.I) := ⊤ ⊓ (g ⁻¹ᵁ Q.V j)
  let W (j : Q.I) (i : P.I) := V j ⊓ (g ⁻¹ᵁ P.V i)
  have hWA (j : Q.I) (i : P.I) : W j i ≤ ⊤ ⊓ (g ⁻¹ᵁ P.V i) :=
    fun _ hy => ⟨hy.1.1,hy.2⟩
  have hWQ (j : Q.I) (i : P.I) : W j i ≤ g ⁻¹ᵁ (Q.V j ⊓ P.V i) :=
    fun _ hy => ⟨hy.1.2,hy.2⟩
  let t (j : Q.I) (i : P.I) : Γ(T,W j i) :=
    (T.presheaf.map (homOfLE (hWA j i)).op (s i)) *
      (T.presheaf.map (homOfLE (hWQ j i)).op (g.app _ (C.q j i).val))^n
  have germt (j : Q.I) (i : P.I) (y : T) (hy : y ∈ W j i) :
      T.presheaf.germ _ y hy (t j i) =
        (T.presheaf.germ (⊤ ⊓ g ⁻¹ᵁ P.V i) y ⟨hy.1.1,hy.2⟩ (s i)) *
          (g.stalkMap y (C.ratio j i (g y) hy.1.2 hy.2))^n := by
    simp only [t,map_mul,map_pow,TopCat.Presheaf.germ_res_apply]
    rw [← Scheme.Hom.germ_stalkMap_apply]
    rfl
  have compatible (j : Q.I) : TopCat.Presheaf.IsCompatible T.presheaf (W j) (t j) := by
    intro i l
    apply TopCat.Presheaf.section_ext T.sheaf
    intro y hy
    change T.presheaf.germ (W j i ⊓ W j l) y hy
        (T.presheaf.map (Opens.infLELeft _ _).op (t j i)) =
      T.presheaf.germ (W j i ⊓ W j l) y hy
        (T.presheaf.map (Opens.infLERight _ _).op (t j l))
    erw [TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply,
      germt j i y hy.1,germt j l y hy.2]
    have hsection := hs i l y hy.1.2 hy.2.2
    have htrans := congrArg (g.stalkMap y)
      (C.source j i l (g y) hy.1.1.2 hy.1.2 hy.2.2)
    rw [map_mul] at htrans
    unfold ratio
    rw [hsection,← htrans]
    simp only [mul_pow]
    ring
  have glued (j : Q.I) : ∃ G : Γ(T,V j), ∀ i, ∀ y (hy : y ∈ W j i),
      T.presheaf.germ (V j) y hy.1 G = T.presheaf.germ (W j i) y hy (t j i) := by
    have hcover : V j ≤ iSup (W j) := by
      intro y hy
      obtain ⟨i,hi⟩ := chart P (g y)
      exact Opens.mem_iSup.mpr ⟨i,hy,hi⟩
    obtain ⟨G,hG,_⟩ := T.sheaf.existsUnique_gluing' (W j) (V j)
      (fun i => homOfLE inf_le_left) hcover (t j) (compatible j)
    refine ⟨G,fun i y hy => ?_⟩
    have hres : T.presheaf.map (homOfLE (inf_le_left : W j i ≤ V j)).op G = t j i :=
      hG i
    have hh := congrArg (T.presheaf.germ (W j i) y hy) hres
    rwa [TopCat.Presheaf.germ_res_apply] at hh
  choose G hG using glued
  refine ⟨G,?_,?_⟩
  · intro j l y hj hl
    obtain ⟨i,hi⟩ := chart P (g y)
    have hj' : y ∈ W j i := ⟨⟨trivial,hj⟩,hi⟩
    have hl' : y ∈ W l i := ⟨⟨trivial,hl⟩,hi⟩
    erw [hG j i y hj',hG l i y hl',germt j i y hj',germt l i y hl']
    have htrans := congrArg (g.stalkMap y) (C.target j l i (g y) hj hl hi)
    rw [map_mul] at htrans
    unfold ratio
    rw [htrans,mul_pow]
    ring
  · intro j i y hj hi
    have hy : y ∈ W j i := ⟨⟨trivial,hj⟩,hi⟩
    exact (hG j i y hy).trans (germt j i y hy)

end BranchComparison
end BCHM.BPF
end
