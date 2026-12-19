module

public import BCHM.Session4.Lines
public import BCHM.Session1.FrameRelations
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
    {P : Line X.S} {D : Divisor X}

/-- A section of a tensor power, written in the frames of a Cartier
divisor, is a single rational function after division by the frames. -/
theorem sectionOfLine {O : X.S.Opens} {n : ℕ} (hp : Presents P D)
    (hg : Generates P (𝟙 X.S) n O) (x : X.S) (hx : x ∈ O) :
    ∃ t : X.F, IsSection (n • D) O 1 t ∧ GeneratesAt (n • D) 1 t x := by
  obtain ⟨s,hcompat,i,hi,hu⟩ := hg x hx
  obtain ⟨f,hf,htr⟩ := hp
  let W (j : P.I) := O ⊓ ((𝟙 X.S : X.S ⟶ X.S) ⁻¹ᵁ P.V j)
  have : Nonempty (W i) := ⟨⟨x,hi⟩⟩
  let u := X.S.germToFunctionField (W i) (s i)
  have hu0 : u ≠ 0 := by
    unfold u
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hi]
    exact Scheme.algebraMap_functionField_ne_zero hu.ne_zero
  let t := u / (f i)^n
  have hne : t ≠ 0 := div_ne_zero hu0 (pow_ne_zero n (hf i).1)
  have hloc (j : P.I) (y : X.S) (hy : y ∈ W j) :
      algebraMap (X.S.presheaf.stalk y) X.S.functionField
        (X.S.presheaf.germ (W j) y hy (s j)) = t * (f j)^n := by
    have : Nonempty (W j) := ⟨⟨y,hy⟩⟩
    have hηi := (genericPoint_specializes x).mem_open (W i).isOpen hi
    have hηj := (genericPoint_specializes y).mem_open (W j).isOpen hy
    let η := genericPoint X.S
    have : Nonempty (P.V i ⊓ P.V j : X.S.Opens) := ⟨⟨η,hηi.2,hηj.2⟩⟩
    have hh := hcompat i j η hηi.1 hηi.2 hηj.2
    rw [Scheme.Hom.stalkMap_id] at hh
    have he : u = (f i / f j)^n * X.S.germToFunctionField (W j) (s j) := by
      letI : Algebra (X.S.presheaf.stalk η) X.S.functionField := stalkFunctionFieldAlgebra X.S η
      have he' := congrArg (algebraMap (X.S.presheaf.stalk η) X.S.functionField) hh
      change algebraMap (X.S.presheaf.stalk η) X.S.functionField
        (X.S.presheaf.germ (W i) η hηi (s i)) =
        algebraMap (X.S.presheaf.stalk η) X.S.functionField
        ((X.S.presheaf.germ (P.V i ⊓ P.V j) η ⟨hηi.2,hηj.2⟩ (P.u i j).val)^n *
          X.S.presheaf.germ (W j) η hηj (s j)) at he'
      rw [map_mul,map_pow] at he'
      unfold u
      rw [← htr i j,← X.S.algebraMap_germ_eq_germToFunctionField hηi,
        ← X.S.algebraMap_germ_eq_germToFunctionField (x := η)
          (U := P.V i ⊓ P.V j) (show η ∈ P.V i ⊓ P.V j from ⟨hηi.2,hηj.2⟩),
        ← X.S.algebraMap_germ_eq_germToFunctionField hηj]
      exact he'
    rw [X.S.algebraMap_germ_eq_germToFunctionField]
    unfold t
    rw [he,div_pow]
    have hfi := (hf i).1
    have hfj := (hf j).1
    field_simp
  have he (Q : Prime X) (j : P.I) (hQ : Q.val ∈ W j) :
      (ord Q t : ℝ) + ((1:ℕ):ℝ) * (n • D) Q = (ord Q (t*(f j)^n) : ℝ) := by
    rw [Finsupp.smul_apply,nsmul_eq_mul,(hf j).2 Q hQ.2]
    unfold ord
    rw [
      Scheme.ord_mul hne (pow_ne_zero n (hf j).1), Scheme.ord_pow]
    simp [ord]
  refine ⟨t,(unroundedSectionTest _ _ _ _ hne).mpr ?_,hne,X.S.basicOpen (s i),
    (X.S.mem_basicOpen _ x hi).mpr hu,?_⟩
  · intro Q hQ
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show Q.val ∈ iSup P.V from P.cover.symm ▸
      (Opens.mem_top Q.val))
    have hW : Q.val ∈ W j := ⟨hQ,hj⟩
    rw [he _ j hW,← hloc j _ hW]
    have hne' : X.S.presheaf.germ (W j) Q.val hW (s j) ≠ 0 := by
      intro hz
      have h := hloc j _ hW
      rw [hz,map_zero] at h
      exact mul_ne_zero hne (pow_ne_zero n (hf j).1) h.symm
    exact_mod_cast Scheme.ord_algebraMap_nonneg hne'
  · intro Q hQ
    have hW : Q.val ∈ W i := X.S.basicOpen_le (s i) hQ
    rw [he _ i hW,← hloc i _ hW,ord,Scheme.ord_algebraMap_eq_zero_of_isUnit
      ((X.S.mem_basicOpen _ _ hW).mp hQ),Int.cast_zero]

theorem semiampleOfLine (hd : Cartier D) (hp : Presents P D) (hs : SemiPull π P (𝟙 X.S)) :
    SemiampleQ π D := by
  obtain ⟨n,hn,hg⟩ := hs
  have hmul (m : ℕ) : Cartier (m • D) := by
    induction m with
    | zero => rw [zero_smul]; exact (Session1.restrict_zero (𝟙 X.S)).1
    | succ m ih => rw [succ_nsmul]; exact Session1.cartier_add ih hd
  refine ⟨n,hn,hmul n,fun V x hx => ?_⟩
  have he := hg V
  rw [Category.id_comp] at he
  exact sectionOfLine hp he x hx

end BCHM.BPF
end
end
