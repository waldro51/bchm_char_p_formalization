module

public import BCHM.Basic

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}

theorem realCartier {D : Divisor X} (h : Cartier D) : RCartier D := by
  exact ⟨1, fun _ => 1, fun _ => D, fun _ => h, by simp⟩

theorem ampleReal {D : Divisor X} (h : Ample π D) : RCartier D := by
  obtain ⟨n, c, A, ha, rfl⟩ := h
  exact ⟨n+1, c, A, fun i => (ha i).2.1, rfl⟩

theorem ampleOfCartier {D : Divisor X} (h : AmpleCartier π D) : Ample π D := by
  exact ⟨0, fun _ => 1, fun _ => D, fun _ => ⟨one_pos, h⟩, by simp⟩

theorem realZero : RCartier (0 : Divisor X) := by
  exact ⟨0, 0, 0, fun i => Fin.elim0 i, by simp⟩

theorem realSmul {D : Divisor X} (h : RCartier D) (r : ℝ) : RCartier (r • D) := by
  obtain ⟨n, c, A, ha, rfl⟩ := h
  exact ⟨n, fun i => r * c i, A, ha, by simp only [Finset.smul_sum, mul_smul]⟩

theorem realAdd {D E : Divisor X} (h : RCartier D) (g : RCartier E) :
    RCartier (D + E) := by
  obtain ⟨m, c, A, ha, rfl⟩ := h
  obtain ⟨n, d, B, hb, rfl⟩ := g
  refine ⟨m+n, Fin.append c d, Fin.append A B, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using ha j
    · intro j
      simpa using hb j
  · simp [Fin.sum_univ_add]

theorem realSub {D E : Divisor X} (h : RCartier D) (g : RCartier E) :
    RCartier (D - E) := by
  simpa [sub_eq_add_neg] using realAdd h (realSmul g (-1))

theorem realSum {ι : Type*} (s : Finset ι) (A : ι → Divisor X) (h : ∀ i, RCartier (A i)) :
    RCartier (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (realZero (X := X))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact realAdd (h a) ih

theorem restrictLinear {f : Y.S ⟶ X.S} {D E : Divisor X} {G H : Divisor Y}
    (h : Restricts f D G) (g : Restricts f E H) (r : ℝ) :
    Restricts f (D + r • E) (G + r • H) := by
  obtain ⟨m, c, A, B, hu, rfl, rfl⟩ := h
  obtain ⟨n, d, L, M, hv, rfl, rfl⟩ := g
  refine ⟨m+n, Fin.append c (fun i => r * d i), Fin.append A L, Fin.append B M, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using hu j
    · intro j
      simpa using hv j
  · simp [Fin.sum_univ_add, Finset.smul_sum, mul_smul]
  · simp [Fin.sum_univ_add, Finset.smul_sum, mul_smul]

/-- A twist coming from the base can use a single equation on the whole vertical curve. -/
theorem restrictBase {D : Divisor X} (h : BaseTwist π D)
    {C : Curve X} (hv : C.Vertical π) : RestrictsCartier C.f D 0 := by
  obtain ⟨hc, I, V, t, hV, he, _⟩ := h
  have hm : π (C.f (genericPoint C.T.S)) ∈ iSup V := by rw [hV]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hm
  have localD (y : C.T.S) : LocalEquation D (C.f y) (t i) := by
    refine ⟨π ⁻¹ᵁ V i, ?_, he i⟩
    change π (C.f y) ∈ V i
    rwa [hv y (genericPoint C.T.S)]
  refine ⟨hc, ?_, t i, 1, localD _, one_ne_zero, ?_⟩
  · intro x
    exact ⟨⊤, 1, trivial, one_ne_zero, fun P _ => by simp [ord, Scheme.ord_one]⟩
  · intro P
    refine ⟨t i, 1, localD _, ⟨1, ?_, ?_⟩, one_ne_zero, ?_⟩
    · rw [map_one, div_self (he i).1]
    · exact map_one _
    · simp [ord, Scheme.ord_one]

end BCHM.Session1
end
end
