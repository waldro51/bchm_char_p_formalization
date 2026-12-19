module

public import BCHM.Session2.AxisLocal
import BCHM.Session2.WallJets
import BCHM.Session2.ResolutionPencilExtension
import BCHM.Session3.LocalFlips
import BCHM.Session2.Sections

/-! The absence of triple intersections reduces the local lifting problem
to adjoining two consecutive axes. Compactness gives one common power. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open PencilReturn Lattice
variable {k : Type u} [Field k] {X : Variety k} {x : X.S} {P : Prime X}
  {u v w t : X.F} {D : Divisor X} {n : ℕ}


variable {p r m : ℕ} {b : Fin r → X.F} {E : Fin m → Prime X}

def Together (E : Fin m → Prime X) (D : Divisor X) (b : Fin r → X.F) (n : ℕ) (x : X.S) : Prop :=
  ∃ (d : ℕ) (f : Fin r → X.F), 0 < d ∧
    (∀ i, Local ((n*d) • D) x (f i)) ∧
    (∃ i, GeneratesAt D (n*d) (f i) x) ∧
    ∀ j, (E j).val ⤳ x → ∀ i, Same (E j) (f i) ((b i)^d)

theorem gather [CharP k p] (hp : p.Prime) (hx : IsNormal X.S) (hd : QCartier D)
    (hap : ∀ i j, i.val + 1 < j.val → Disjoint (E i).locus (E j).locus)
    (hz : ∀ i, D (E i) = 0)
    (hs : ∀ i j, i.val + 1 = j.val → ∀ t, Agrees (E i) (E j) D (b t))
    (ha : ∀ i, (E i).val ⤳ x → At (E i) D b n x)
    (he : ∃ i, (E i).val ⤳ x) : Together E D b n x := by
  have hb (i j) (hi : (E i).val ⤳ x) (hj : (E j).val ⤳ x) : j.val ≤ i.val+1 :=
    le_of_not_gt fun h => Set.disjoint_left.mp (hap i j h) hi.mem_closure hj.mem_closure
  by_cases h : ∃ i j, i < j ∧ (E i).val ⤳ x ∧ (E j).val ⤳ x
  · obtain ⟨i,j,hij,hi,hj⟩ := h
    have h' : i.val+1 = j.val := le_antisymm hij (hb i j hi hj)
    obtain ⟨d,f,hd,hf,hg,he⟩ := pairList hp hx hi hj (hz i) (hz j) hd (hs i j h')
      (ha i hi) (ha j hj)
    refine ⟨d,f,hd,hf,hg,fun l hl t => ?_⟩
    have h₁ := hb i l hi hl
    have h₂ := hb l j hl hj
    rcases (show l = i ∨ l = j by omega) with rfl|rfl
    · exact (he t).1
    · exact (he t).2
  obtain ⟨i,hi⟩ := he
  obtain ⟨d,f,hd,hf,hg,he⟩ := oneList hi (ha i hi)
  refine ⟨d,f,hd,hf,hg,fun l hl t => ?_⟩
  have hl' : l = i := le_antisymm (le_of_not_gt fun h' => h ⟨i,l,h',hi,hl⟩)
    (le_of_not_gt fun h' => h ⟨l,i,h',hl,hi⟩)
  rw [hl']
  exact (he t).1

theorem nearby (h : Together E D b n x) :
    ∃ (V : X.S.Opens) (d : ℕ) (f : Fin r → X.F), x ∈ V ∧ 0 < d ∧
      ∀ y ∈ V, (∀ i, Local ((n*d) • D) y (f i)) ∧
        (∃ i, GeneratesAt D (n*d) (f i) y) ∧
        ∀ j, (E j).val ⤳ y → ∀ i, Same (E j) (f i) ((b i)^d) := by
  obtain ⟨d,f,hd,hf,⟨i,hi,U,hU,he⟩,hh⟩ := h
  let V : X.S.Opens := ⟨⋂ i, {y | Local ((n*d) • D) y (f i)},
    isOpen_iInter_of_finite fun _ => WallChart.localOpen _ _⟩
  let Z (j) : Set X.S := {y | (E j).val ⤳ y → (E j).val ⤳ x}
  have ho (j) : IsOpen (Z j) := by
    by_cases hj : (E j).val ⤳ x
    · simpa [Z,hj] using (isOpen_univ (α := X.S))
    have he : Z j = ((E j).locus)ᶜ := by
      ext y
      simp only [Z,Set.mem_setOf_eq,hj,imp_false,Set.mem_compl_iff,Prime.locus,
        ← specializes_iff_mem_closure]
    rw [he]
    exact isClosed_closure.isOpen_compl
  let O : X.S.Opens := ⟨⋂ j, Z j,isOpen_iInter_of_finite ho⟩
  refine ⟨U ⊓ V ⊓ O,d,f,⟨⟨hU,Set.mem_iInter.mpr hf⟩,Set.mem_iInter.mpr fun _ h => h⟩,hd,
    fun y hy => ⟨Set.mem_iInter.mp hy.1.2,⟨i,hi,U,hy.1.1,he⟩,fun j hj =>
      hh j (Set.mem_iInter.mp hy.2 j hj)⟩⟩

theorem unionGeneration (hx : IsNormal X.S) (hd : QCartier D) (hn : 0 < n)
    (hz : ∀ i, D (E i) = 0) {Z : Set X.S} (hc : IsClosed Z)
    (hcov : ∀ x ∈ Z, ∃ i, (E i).val ⤳ x) (h : ∀ x ∈ Z, Together E D b n x) :
    GeneratedOn D Z := by
  obtain ⟨l,hl,hL⟩ := hd
  choose V d f hV hd hf using fun x : Z => nearby (h x.val x.property)
  have := X.compact
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hc.isCompact
  let O (x : Z) : Opens Z := ⟨Subtype.val ⁻¹' (V x : Set X.S),(V x).isOpen.preimage continuous_subtype_val⟩
  obtain ⟨c,hc,hcov'⟩ := Session3.Models.common_multiple O hV d hd
  let I := {x : Z // d x ∣ c}
  let m := c*l
  have he (x : I) : ∃ r, m = d x.val * r := dvd_mul_of_dvd_left x.property _
  choose e he using he
  let g (x : I) (i) := f x.val i ^ e x
  have hg (x : I) (y : X.S) (hy : y ∈ V x.val) (i) :
      Local ((n*m) • D) y (g x i) := by
    rw [he x,← mul_assoc,Nat.mul_comm _ (e x),mul_smul]
    exact localPow ((hf x.val y hy).1 i) _
  have hs (x : I) (y : X.S) (hy : y ∈ V x.val) (j) (hj : (E j).val ⤳ y) (i) :
      Same (E j) (g x i) (b i ^ m) := by
    rw [he x,pow_mul]
    have hu := hf x.val y hy
    exact samePower hx (hu.2.2 j hj i) (regAt hx hj (hu.1 i) (by simp [hz])) _
  refine ⟨n*m,I,fun i => V i.val,r,g,Nat.mul_pos hn (Nat.mul_pos hc hl),?_,?_,
    fun x i => sectionOn.mpr (fun y hy => hg x y hy i),fun x y _ hy => ?_,fun x z i y hy hxy hzy => ?_⟩
  · unfold m
    rw [mul_smul,mul_smul]
    exact cartierNat (cartierNat hL _) _
  · intro y hy
    obtain ⟨x,hx,he⟩ := hcov' ⟨y,hy⟩
    exact ⟨⟨x,he⟩,hx⟩
  · obtain ⟨i,hi⟩ := (hf x.val y hy).2.1
    rw [he x,← mul_assoc]
    exact ⟨i,powerGenerates hi _⟩
  obtain ⟨j,hj⟩ := hcov y hy
  rcases (hs x y hxy j hj i).compare (hs z y hzy j hj i) hx with h | h
  · exact .inl (sub_eq_zero.mpr h)
  refine .inr ⟨E j,hj,?_⟩
  rw [Finsupp.smul_apply,hz,smul_zero,add_zero,Int.cast_pos]
  exact h

end BCHM.Comparison.Axis
end
