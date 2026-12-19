module

public import BCHM.Numerical
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open scoped Classical
universe u
namespace BCHM.Residues

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

variable {V : U.S.Opens} {D : Divisor X} {r j : ℕ}

abbrev part (π : X.S ⟶ U.S) (D : Divisor X) (V : U.S.Opens) (r j : ℕ) :=
  {f ∈ SectionAlgebra π D V | ∀ m, m % r ≠ j → f.coeff m = 0}

theorem addSections (hx : IsNormal X.S) {W : X.S.Opens} {m : ℕ} {f g : X.F}
    (hf : IsSection D W m f) (hg : IsSection D W m g) : IsSection D W m (f+g) := by
  by_cases h : f+g = 0
  · exact .inl h
  rcases hf with rfl | hf
  · simpa using (show IsSection D W m g from hg)
  rcases hg with rfl | hg
  · simpa using (show IsSection D W m f from .inr hf)
  refine .inr fun P hp => ?_
  have := primeStalkDVR hx P
  have h₁ := hf P hp
  have h₂ := hg P hp
  have h₃ := Scheme.ord_add (x := P.val) h
  unfold ord at *
  omega

theorem sumSections (hx : IsNormal X.S) {W : X.S.Opens} {m : ℕ} {ι : Type*}
    {s : Finset ι} {f : ι → X.F} (h : ∀ i ∈ s, IsSection D W m (f i)) :
    IsSection D W m (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact .inl (Finset.sum_empty)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact addSections hx (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def sections (hx : IsNormal X.S) (π : X.S ⟶ U.S) (D : Divisor X) (V : U.S.Opens) :
    Subring (Polynomial X.F) where
  carrier := SectionAlgebra π D V
  zero_mem' m := .inl (by simp)
  one_mem' m := by
    by_cases h : m = 0
    · subst m; exact .inr fun P _ => by simp [ord]
    · exact .inl (by simp [coeff_one, h])
  neg_mem' := by
    intro f hf m
    rw [coeff_neg]
    rcases hf m with hz | he
    · exact .inl (by simp [hz])
    exact .inr fun P hp => by simpa only [ord, Scheme.ord_neg] using he P hp
  add_mem' := by
    intro f g hf hg m
    rw [coeff_add]
    exact addSections hx (hf m) (hg m)
  mul_mem' := by
    intro f g hf hg m
    rw [coeff_mul]
    apply sumSections hx
    intro ij hij
    exact (Finset.mem_antidiagonal.mp hij) ▸ sectionMul D _ _ _ _ _ (hf ij.1) (hg ij.2)

theorem scalarSection {W : X.S.Opens} [Nonempty W] (a : Γ(X.S, W)) :
    IsSection D W 0 (X.S.germToFunctionField W a) := by
  by_cases h : a = 0
  · exact .inl (by simp [h])
  refine .inr fun P hP => ?_
  simp only [Nat.cast_zero, zero_mul, Int.floor_zero, add_zero]
  exact Scheme.ord_algebraMap_section_nonneg (U := W) ⟨P.val,hP⟩ h

theorem monoMem {m : ℕ} {f : X.F} (h : IsSection D (π ⁻¹ᵁ V) m f) :
    monomial m f ∈ SectionAlgebra π D V := by
  intro i
  by_cases hi : m = i
  · subst i; simpa
  · exact .inl (by simp [coeff_monomial, hi])

theorem partMono {m : ℕ} {f : X.F} (h : IsSection D (π ⁻¹ᵁ V) m f) (hm : m % r = j) :
    monomial m f ∈ part π D V r j :=
  ⟨monoMem h, fun i hi => by
    have he : m ≠ i := by rintro rfl; exact hi hm
    simp [coeff_monomial, he]⟩

theorem partAdd (hx : IsNormal X.S) {f g : Polynomial X.F}
    (hf : f ∈ part π D V r j) (hg : g ∈ part π D V r j) :
    f+g ∈ part π D V r j :=
  ⟨(sections hx π D V).add_mem hf.1 hg.1, fun m hm => by rw [coeff_add, hf.2 m hm, hg.2 m hm, add_zero]⟩

theorem partZero : 0 ∈ part π D V r j :=
  ⟨fun _ => .inl (by simp), fun _ _ => by simp⟩

theorem partMul (hx : IsNormal X.S) {f g : Polynomial X.F}
    (hf : f ∈ part π D V r 0) (hg : g ∈ part π D V r 0) :
    f*g ∈ part π D V r 0 := by
  refine ⟨(sections hx π D V).mul_mem hf.1 hg.1, fun m hm => ?_⟩
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  by_cases h : ij.1 % r = 0
  · have h' : ij.2 % r ≠ 0 := by
      intro he
      apply hm
      rw [← Finset.mem_antidiagonal.mp hij, Nat.add_mod, h, he, add_zero, Nat.zero_mod]
    rw [hg.2 _ h', mul_zero]
  · rw [hf.2 _ h, zero_mul]

def span (hx : IsNormal X.S) (π : X.S ⟶ U.S) (D : Divisor X) (V : U.S.Opens)
    (r : ℕ) {n : ℕ} (G : Fin n → Polynomial X.F) : AddSubmonoid (Polynomial X.F) where
  carrier := {f | ∃ a : Fin n → Polynomial X.F,
    (∀ i, a i ∈ part π D V r 0) ∧ f = ∑ i, a i * G i}
  zero_mem' := ⟨fun _ => 0, fun _ => partZero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨fun i => a i + b i, fun i => partAdd hx (ha i) (hb i),
      by simp only [add_mul, Finset.sum_add_distrib]⟩

theorem genMem (hx : IsNormal X.S) {n : ℕ} (G : Fin n → Polynomial X.F) (i : Fin n) :
    G i ∈ span hx π D V r G := by
  refine ⟨fun j => if i = j then 1 else 0, fun j => ?_, by simp⟩
  dsimp only
  split
  · exact ⟨(sections hx π D V).one_mem, fun m hm => by
      have h : m ≠ 0 := by rintro rfl; simp at hm
      simp [coeff_one, h]⟩
  · exact partZero

theorem mulSpan (hx : IsNormal X.S) {n : ℕ} {G : Fin n → Polynomial X.F}
    {f g : Polynomial X.F} (hf : f ∈ part π D V r 0) (hg : g ∈ span hx π D V r G) :
    f*g ∈ span hx π D V r G := by
  obtain ⟨a, ha, rfl⟩ := hg
  exact ⟨fun i => f * a i, fun i => partMul hx hf (ha i),
    by simp only [Finset.mul_sum, mul_assoc]⟩

def scalar (π : X.S ⟶ U.S) (V : U.S.Opens) [Nonempty (π ⁻¹ᵁ V)] (a : Γ(U.S, V)) : X.F :=
  X.S.germToFunctionField (π ⁻¹ᵁ V) (π.app V a)

def fixed (π : X.S ⟶ U.S) (D : Divisor X) (V : U.S.Opens) [Nonempty (π ⁻¹ᵁ V)] :=
  ∀ m : ℕ, ∃ (n : ℕ) (G : Fin n → X.F), (∀ i, IsSection D (π ⁻¹ᵁ V) m (G i)) ∧
    ∀ f : X.F, IsSection D (π ⁻¹ᵁ V) m f → ∃ a : Fin n → Γ(U.S, V),
      f = ∑ i, scalar π V (a i) * G i

def multiplies (π : X.S ⟶ U.S) (D : Divisor X) (V : U.S.Opens) (r j : ℕ) :=
  ∃ N : ℕ, ∀ a ≥ N, ∀ s : X.F, IsSection D (π ⁻¹ᵁ V) ((a+1)*r+j) s →
    ∃ (n : ℕ) (f g : Fin n → X.F),
      (∀ i, IsSection D (π ⁻¹ᵁ V) r (f i) ∧ IsSection D (π ⁻¹ᵁ V) (a*r+j) (g i)) ∧
      s = ∑ i, f i * g i

variable [Nonempty (π ⁻¹ᵁ V)]

/-- For one fixed degree, express each section monomial in terms of
the chosen monomials via the coefficients from the base. -/
theorem fixedMonomials (h : fixed π D V) (m : ℕ) :
    ∃ (n : ℕ) (G : Fin n → Polynomial X.F),
      (∀ i, G i ∈ part π D V r (m%r)) ∧
      ∀ S : AddSubmonoid (Polynomial X.F), (∀ i, G i ∈ S) →
        (∀ a : Γ(U.S, V), ∀ y ∈ S, C (scalar π V a) * y ∈ S) →
        ∀ z, IsSection D (π ⁻¹ᵁ V) m z → monomial m z ∈ S := by
  obtain ⟨n, G, hG, he⟩ := h m
  refine ⟨n, fun i => monomial m (G i), fun i => partMono (hG i) rfl, ?_⟩
  intro S hs hsc z hz
  obtain ⟨a, rfl⟩ := he z hz
  rw [map_sum]
  exact S.sum_mem fun i _ => by rw [← C_mul_monomial]; exact hsc _ _ (hs i)

/-- The initial monomials in degrees through the multiplication threshold
generate the entire residue class using scalars and degree-r monomials. -/
theorem generatingFamily (h : fixed π D V) (j : Fin r) (hm : multiplies π D V r j) :
    ∃ (n : ℕ) (G : Fin n → Polynomial X.F),
      (∀ i, G i ∈ part π D V r j) ∧
      ∀ S : AddSubmonoid (Polynomial X.F), (∀ i, G i ∈ S) →
        (∀ a : Γ(U.S, V), ∀ y ∈ S, C (scalar π V a) * y ∈ S) →
        (∀ x, IsSection D (π ⁻¹ᵁ V) r x → ∀ y ∈ S, monomial r x * y ∈ S) →
        ∀ f ∈ part π D V r j, f ∈ S := by
  obtain ⟨N, hN⟩ := hm
  choose n G hG he using fun i : Fin (N+1) => fixedMonomials (r := r) h (i.val*r+j.val)
  let e := (Fintype.equivFin (Σ i : Fin (N+1), Fin (n i))).symm
  refine ⟨_, fun u => G (e u).1 (e u).2, fun u => ?_, ?_⟩
  · have h' := hG (e u).1 (e u).2
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt] at h'
    exact h'
  intro S hS hsc hmul
  have hmono (a : ℕ) : ∀ z, IsSection D (π ⁻¹ᵁ V) (a*r+j.val) z →
      monomial (a*r+j.val) z ∈ S := by
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      by_cases ha : a ≤ N
      · let i : Fin (N+1) := ⟨a, by omega⟩
        refine he i S (fun l => ?_) hsc
        obtain ⟨u, hu⟩ := e.surjective ⟨i,l⟩
        have h' := hS u
        change G (e u).1 (e u).2 ∈ S at h'
        rw [hu] at h'
        exact h'
      · cases a with
        | zero => omega
        | succ a =>
          intro z hz
          obtain ⟨m, f, g, hfg, rfl⟩ := hN a (by omega) z hz
          rw [map_sum]
          refine S.sum_mem fun i _ => ?_
          have hi := hmul _ (hfg i).1 _ (ih a (Nat.lt_succ_self _) _ (hfg i).2)
          rwa [monomial_mul_monomial, show r+(a*r+j.val)=(a+1)*r+j.val by ring] at hi
  intro f hf
  rw [as_sum_support f]
  refine S.sum_mem fun m hfm => ?_
  have hmod : m % r = j.val := Classical.byContradiction fun hn =>
    (Polynomial.mem_support_iff.mp hfm) (hf.2 m hn)
  have hdeg : (m/r)*r+j.val = m := by
    rw [Nat.mul_comm, Nat.add_comm, ← hmod, Nat.mod_add_div]
  have hcoeff := hf.1 m
  exact (show ∀ z, IsSection D (π ⁻¹ᵁ V) m z → monomial m z ∈ S from
    hdeg ▸ hmono (m/r)) _ hcoeff

theorem finitePart (hx : IsNormal X.S) (h : fixed π D V)
    (j : Fin r) (hm : multiplies π D V r j) :
    ∃ (n : ℕ) (G : Fin n → Polynomial X.F), (∀ i, G i ∈ part π D V r j) ∧
      ∀ f ∈ part π D V r j, ∃ a : Fin n → Polynomial X.F,
        (∀ i, a i ∈ part π D V r 0) ∧ f = ∑ i, a i * G i := by
  obtain ⟨n, G, hG, he⟩ := generatingFamily h j hm
  refine ⟨n, G, hG, he (span hx π D V r G) (genMem hx G) ?_ ?_⟩
  · intro a y hy
    rw [← monomial_zero_left]
    exact mulSpan hx (partMono (scalarSection _) (Nat.zero_mod r)) hy
  · intro x hx' y hy
    exact mulSpan hx (partMono hx' (Nat.mod_self r)) hy

theorem finiteOnOpen (hx : IsNormal X.S) (h : fixed π D V)
    (hm : ∀ j : Fin r, multiplies π D V r j)
    (hs : ∀ f ∈ SectionAlgebra π D V,
      ∃ g : Fin r → Polynomial X.F, (∀ j, g j ∈ part π D V r j.val) ∧ f = ∑ j, g j) :
    ∃ G : Set (Polynomial X.F), G.Finite ∧ G ⊆ SectionAlgebra π D V ∧
      SectionAlgebra π D V = (Subring.closure
        ((Set.range fun s : Γ(U.S, V) => C (scalar π V s)) ∪ G) : Set (Polynomial X.F)) := by
  obtain ⟨n, H, hH, hgen⟩ := fixedMonomials (r := r) h r
  choose m G hG he using fun j : Fin r => generatingFamily h j (hm j)
  let A := Set.range H ∪ ⋃ j, Set.range (G j)
  let B := Set.range fun s : Γ(U.S, V) => C (scalar π V s)
  have ha : A ⊆ SectionAlgebra π D V := by
    rintro _ (⟨i, rfl⟩ | h')
    · exact (hH i).1
    · obtain ⟨j, i, rfl⟩ := Set.mem_iUnion.mp h'
      exact (hG j i).1
  have hb : B ⊆ SectionAlgebra π D V := by
    rintro _ ⟨a, rfl⟩
    dsimp only
    rw [← monomial_zero_left]
    exact monoMem (scalarSection _)
  refine ⟨A, (Set.finite_range H).union (Set.finite_iUnion (fun j => Set.finite_range (G j))),
    ha, Set.Subset.antisymm ?_ ?_⟩
  · let S := Subring.closure (B ∪ A)
    have hsc (a : Γ(U.S, V)) (y : Polynomial X.F) (hy : y ∈ S) :
        C (scalar π V a) * y ∈ S :=
      S.mul_mem (Subring.subset_closure (Or.inl ⟨a, rfl⟩)) hy
    have hmul (x : X.F) (hx' : IsSection D (π ⁻¹ᵁ V) r x) (y : Polynomial X.F) (hy : y ∈ S) :
        monomial r x * y ∈ S :=
      S.mul_mem (hgen S.toAddSubmonoid (fun i =>
        Subring.subset_closure (Or.inr (Or.inl ⟨i, rfl⟩))) hsc x hx') hy
    intro f hf
    obtain ⟨g, hg, rfl⟩ := hs f hf
    refine S.sum_mem fun j _ => he j S.toAddSubmonoid (fun i => ?_) hsc hmul _ (hg j)
    exact Subring.subset_closure (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j, i, rfl⟩)))
  · exact show Subring.closure (B ∪ A) ≤ sections hx π D V from
      Subring.closure_le.mpr (Set.union_subset hb ha)

theorem pulledNonempty {W : Variety k} (a : Modification W X) :
    Nonempty ((a.f ≫ π) ⁻¹ᵁ V) := by
  have e := congrArg (fun f : Spec W.S.functionField ⟶ X.S =>
    f (IsLocalRing.closedPoint W.S.functionField)) a.generic
  dsimp only at e
  erw [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint, Scheme.Hom.comp_apply,
    Spec_closedPoint, Scheme.fromSpecStalk_closedPoint] at e
  refine ⟨⟨genericPoint W.S, show a.f (genericPoint W.S) ∈ π ⁻¹ᵁ V from ?_⟩⟩
  rw [e]
  obtain ⟨x, hx⟩ := (Classical.arbitrary (π ⁻¹ᵁ V))
  exact ((genericPoint_spec X.S).specializes trivial).mem_open (π ⁻¹ᵁ V).isOpen hx

theorem scalarPull {W : Variety k} (a : Modification W X)
    [Nonempty ((a.f ≫ π) ⁻¹ᵁ V)] (s : Γ(U.S, V)) :
    a.pull (scalar π V s) = scalar (a.f ≫ π) V s := by
  obtain ⟨w, hw⟩ := (Classical.arbitrary ((a.f ≫ π) ⁻¹ᵁ V))
  change a.f w ∈ π ⁻¹ᵁ V at hw
  have h := a.pull_stalk w (X.S.presheaf.germ (π ⁻¹ᵁ V) (a.f w) hw (π.app V s))
  rw [X.S.algebraMap_germ_eq_germToFunctionField hw, Scheme.Hom.germ_stalkMap_apply] at h
  exact h.symm.trans (W.S.algebraMap_germ_eq_germToFunctionField
    (U := (a.f ≫ π) ⁻¹ᵁ V) (x := w) hw _)

theorem scalarCongr {f g : X.S ⟶ U.S} [Nonempty (f ⁻¹ᵁ V)] [Nonempty (g ⁻¹ᵁ V)]
    (h : f = g) (s : Γ(U.S, V)) : scalar f V s = scalar g V s := by
  subst g
  rfl

theorem sameScalars (φ : BirationalContraction π)
    [Nonempty (φ.ρ ⁻¹ᵁ V)] (s : Γ(U.S, V)) :
    (φ.a.pull.trans φ.b.pull.symm) (scalar π V s) = scalar φ.ρ V s := by
  have ha := pulledNonempty (π := π) (V := V) φ.a
  have hb := pulledNonempty (π := φ.ρ) (V := V) φ.b
  exact φ.b.pull.symm_apply_eq.mpr
    ((scalarPull φ.a s).trans ((scalarCongr φ.overBase s).trans (scalarPull φ.b s).symm))

theorem transport {G : Divisor X} (φ : BirationalContraction π) (H : Divisor φ.Y)
    (he : ∀ V, Polynomial.map (φ.a.pull.trans φ.b.pull.symm).toRingHom ''
        SectionAlgebra π G V = SectionAlgebra φ.ρ H V)
    (hfg : FinitelyGeneratedOver φ.ρ H) : FinitelyGeneratedOver π G := by
  intro W hw
  have hW := pulledNonempty (π := π) (V := W.1) φ.a
  rw [φ.overBase] at hW
  obtain ⟨w, hw'⟩ := Classical.arbitrary ((φ.b.f ≫ φ.ρ) ⁻¹ᵁ W.1)
  have hY : Nonempty (φ.ρ ⁻¹ᵁ W.1) := ⟨⟨φ.b.f w, hw'⟩⟩
  obtain ⟨S, hs, hS, hspan⟩ := hfg W
  let e := Polynomial.mapEquiv (φ.a.pull.trans φ.b.pull.symm)
  have he' : e '' SectionAlgebra π G W.1 = SectionAlgebra φ.ρ H W.1 := he _
  have hi : e.symm '' SectionAlgebra φ.ρ H W.1 = SectionAlgebra π G W.1 := by
    rw [← he', Set.image_image]
    simp
  let B := Set.range fun s : Γ(U.S, W.1) => C (scalar φ.ρ W.1 s)
  let A := Set.range fun s : Γ(U.S, W.1) => C (scalar π W.1 s)
  have hb : e.symm '' B = A := by
    unfold B A
    rw [← Set.range_comp']
    refine congrArg Set.range (funext fun s => e.symm_apply_eq.mpr ?_)
    change _ = Polynomial.map (φ.a.pull.trans φ.b.pull.symm).toRingHom (C (scalar π W.1 s))
    rw [Polynomial.map_C]
    exact congrArg C (sameScalars φ s).symm
  refine ⟨e.symm '' S, hs.image _, (Set.image_mono hS).trans hi.le, ?_⟩
  change SectionAlgebra φ.ρ H W.1 = (Subring.closure (B ∪ S) : Set (Polynomial φ.Y.F)) at hspan
  change SectionAlgebra π G W.1 = (Subring.closure (A ∪ e.symm '' S) : Set (Polynomial X.F))
  rw [← hi, hspan, ← hb, ← Set.image_union]
  exact congrArg (fun R : Subring (Polynomial X.F) => (R : Set (Polynomial X.F)))
    (RingHom.map_closure e.symm.toRingHom (B ∪ S))

end BCHM.Residues
end
end
