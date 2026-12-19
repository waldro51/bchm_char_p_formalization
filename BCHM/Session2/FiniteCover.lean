module

public import BCHM.Types.Comparison
public import BCHM.Session5.Residues
import BCHM.Session1.ChartClearing
import BCHM.Session2.ResolutionStalk
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Descent of finite generation over a principal open cover of an affine
base. The same scalar must clear the poles of all coefficients in each
chosen polynomial. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open scoped Classical
universe u
namespace BCHM.Comparison.FiniteCover
variable {k : Type u} [Field k] {X Y : Variety k}
  {D : Divisor Y} {a : Modification Y X}

theorem regOpen (f : X.F) : IsOpen {x | Reg x f} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨t, ht⟩
  obtain ⟨V, hv, r, rfl⟩ := X.S.presheaf.exists_germ_eq t
  have : Nonempty V := ⟨⟨x,hv⟩⟩
  rw [X.S.algebraMap_germ_eq_germToFunctionField hv] at ht
  exact ⟨V, fun y hy => ⟨_, (X.S.algebraMap_germ_eq_germToFunctionField hy r).trans ht⟩,
    V.isOpen, hv⟩

def scalar (a : Modification Y X) (V : X.S.Opens) [Nonempty V] :
    Γ(X.S,V) →+* Polynomial Y.F :=
  Polynomial.C.comp (a.pull.toRingHom.comp (X.S.germToFunctionField V).hom)

theorem scalarEq (a : Modification Y X) (V : X.S.Opens) [Nonempty V]
    [Nonempty (a.f ⁻¹ᵁ V)] (t : Γ(X.S,V)) :
    scalar a V t = C (Y.S.germToFunctionField _ (a.f.app V t)) := by
  change C (a.pull (X.S.germToFunctionField V t)) = _
  obtain ⟨x, hx⟩ := Classical.choice (show Nonempty (a.f ⁻¹ᵁ V) from inferInstance)
  rw [← Y.S.algebraMap_germ_eq_germToFunctionField hx,
    ← Scheme.Hom.germ_stalkMap_apply a.f V x hx, a.pull_stalk,
    X.S.algebraMap_germ_eq_germToFunctionField (x := a.f x) (U := V) hx]

variable {V : X.S.Opens} [Nonempty V]

theorem clearOne (hy : IsNormal Y.S) [Nonempty (a.f ⁻¹ᵁ V)]
    (t : Γ(X.S,V)) [Nonempty (a.f ⁻¹ᵁ X.S.basicOpen t)] (m : ℕ) {s : Y.F}
    (hs : IsSection D (a.f ⁻¹ᵁ X.S.basicOpen t) m s) :
    ∃ l : ℕ, ∀ n ≥ l, IsSection D (a.f ⁻¹ᵁ V) m
      ((Y.S.germToFunctionField _ (a.f.app V t))^n*s) := by
  by_cases hs0 : s = 0
  · exact ⟨0, fun n _ => .inl (by simp [hs0])⟩
  let b := a.f.app V t
  let g := Y.S.germToFunctionField _ b
  have hb : Y.S.basicOpen b = a.f ⁻¹ᵁ X.S.basicOpen t := (a.f.preimage_basicOpen t).symm
  obtain ⟨x,hx⟩ := Classical.choice (show Nonempty (a.f ⁻¹ᵁ X.S.basicOpen t) from inferInstance)
  rw [← hb] at hx
  have hg : g ≠ 0 := by
    rw [show g = Y.S.germToFunctionField _ b from rfl,
      ← Y.S.algebraMap_germ_eq_germToFunctionField (Y.S.basicOpen_le b hx)]
    exact Scheme.algebraMap_functionField_ne_zero ((Y.S.mem_basicOpen b _ _).mp hx).ne_zero
  have hz (P : Prime Y) (hp : P.val ∈ a.f ⁻¹ᵁ X.S.basicOpen t) :
      (ord P g : ℝ) + (0 : Divisor Y) P = 0 := by
    rw [← hb] at hp
    rw [ord, show g = Y.S.germToFunctionField _ b from rfl,
      ← Y.S.algebraMap_germ_eq_germToFunctionField (Y.S.basicOpen_le b hp),
      Scheme.ord_algebraMap_eq_zero_of_isUnit ((Y.S.mem_basicOpen b P.val _).mp hp)]
    simp
  have hp (P : Prime Y) (h : P.val ∈ a.f ⁻¹ᵁ V) (h' : P.val ∉ a.f ⁻¹ᵁ X.S.basicOpen t) :
      0 < (ord P g : ℝ) + (0 : Divisor Y) P := by
    have := primeStalkDVR hy P
    rw [← hb] at h'
    rw [Finsupp.zero_apply, add_zero, Int.cast_pos, ord]
    unfold g at hg ⊢
    rw [← Y.S.algebraMap_germ_eq_germToFunctionField h] at hg ⊢
    have hn : Y.S.presheaf.germ _ _ h b ≠ 0 := fun e => hg (by rw [e,map_zero])
    exact (Scheme.mem_maximalIdeal_iff_one_le_ord hn).mp
      (fun hu => h' ((Y.S.mem_basicOpen b P.val h).mpr hu))
  obtain ⟨l, hl⟩ := Session1.clear_poles (m • D) 0 s g hs0 hg
    (fun P h => by
      rw [Finsupp.smul_apply,nsmul_eq_mul]
      exact (unroundedSectionTest _ _ _ _ hs0).mp hs P h) hz hp
  refine ⟨l, fun n hn => ?_⟩
  have hs' : IsSection D (a.f ⁻¹ᵁ V) m (s*g^l) := by
    apply (unroundedSectionTest _ _ _ _ (mul_ne_zero hs0 (pow_ne_zero _ hg))).mpr
    simpa only [smul_zero, add_zero, Finsupp.smul_apply, nsmul_eq_mul] using hl
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h0 : IsSection D (a.f ⁻¹ᵁ V) 0 (g^r) := by
    simpa only [map_pow] using
      (BCHM.Residues.scalarSection (D := D) (b^r))
  change IsSection _ _ _ (g^(l+r)*s)
  rw [pow_add, mul_comm, ← mul_assoc]
  simpa only [add_zero] using sectionMul D _ _ _ _ _ hs' h0

private theorem clearPoly (hy : IsNormal Y.S) [Nonempty (a.f ⁻¹ᵁ V)]
    (t : Γ(X.S,V)) [Nonempty (a.f ⁻¹ᵁ X.S.basicOpen t)] (s : Polynomial Y.F)
    (hs : s ∈ SectionAlgebra a.f D (X.S.basicOpen t)) :
    ∃ n : ℕ, (scalar a V t)^n * s ∈ SectionAlgebra a.f D V := by
  choose n hn using fun m => clearOne (a := a) hy t m (hs m)
  refine ⟨s.support.sup n, fun m => ?_⟩
  rw [scalarEq, ← map_pow, coeff_C_mul]
  by_cases hm : m ∈ s.support
  · exact hn m _ (Finset.le_sup hm)
  exact .inl (by rw [notMem_support_iff.mp hm, mul_zero])

private def saturate {R : Type u} [CommRing R] (B : Subring R) (t : R) (ht : t ∈ B) :
    Subring R where
  carrier := {s | ∃ n : ℕ, t^n * s ∈ B}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro s s' ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n+m, ?_⟩
    rw [pow_add, mul_add, mul_assoc _ _ s', mul_comm (t^n) (t^m), mul_assoc]
    exact B.add_mem (B.mul_mem (B.pow_mem ht _) hn) (B.mul_mem (B.pow_mem ht _) hm)
  neg_mem' := by
    rintro s ⟨n, hn⟩
    exact ⟨n, by rw [mul_neg]; exact B.neg_mem hn⟩
  mul_mem' := by
    rintro s s' ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n+m, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact B.mul_mem hn hm

private def clearingIdeal {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (B : Subring S) (h : ∀ b, φ b ∈ B) (s : S) : Ideal R where
  carrier := {t | φ t * s ∈ B}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change φ (v+w) * s ∈ B
    rw [map_add, add_mul]
    exact B.add_mem hv hw
  smul_mem' := by
    intro v w hw
    change φ (v • w) * s ∈ B
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact B.mul_mem (h v) hw

private theorem scalarRestrict (hV : IsAffineOpen V)
    (t : Γ(X.S,V)) [Nonempty (X.S.basicOpen t)]
    (s : Γ(X.S,X.S.basicOpen t)) :
    ∃ (m : ℕ) (b : Γ(X.S,V)),
      scalar a V t ^ m * scalar a (X.S.basicOpen t) s = scalar a V b := by
  have := hV.isLocalization_basicOpen t
  obtain ⟨⟨b,_,m,rfl⟩,hb⟩ := IsLocalization.surj (Submonoid.powers t) s
  have hf (b : Γ(X.S,V)) : scalar a (X.S.basicOpen t)
      (algebraMap Γ(X.S,V) Γ(X.S,X.S.basicOpen t) b) = scalar a V b :=
    congrArg (fun z => C (a.pull z)) (TopCat.Presheaf.germ_res_apply _ _ _ _ _)
  have he := congrArg (scalar a (X.S.basicOpen t)) hb
  change scalar a _ (s * algebraMap Γ(X.S,V) Γ(X.S,X.S.basicOpen t) (t^m)) =
    scalar a _ (algebraMap Γ(X.S,V) Γ(X.S,X.S.basicOpen t) b) at he
  rw [map_mul,hf,hf,map_pow,mul_comm] at he
  exact ⟨m,b,he⟩

private def FiniteOn (a : Modification Y X) (D : Divisor Y) (V : X.S.Opens) [Nonempty V] : Prop :=
  ∃ G : Set (Polynomial Y.F), G.Finite ∧ G ⊆ SectionAlgebra a.f D V ∧
    SectionAlgebra a.f D V = (Subring.closure (Set.range (scalar a V) ∪ G) : Set (Polynomial Y.F))

private theorem preimageNonempty (a : Modification Y X) (U : X.S.Opens) [Nonempty U] :
    Nonempty (a.f ⁻¹ᵁ U) := by
  obtain ⟨x,hx⟩ := Classical.choice (show Nonempty U from inferInstance)
  obtain ⟨y,rfl⟩ := Resolution.surjective a x
  exact ⟨⟨y,hx⟩⟩

private theorem localGenerators (hy : IsNormal Y.S) (hV : IsAffineOpen V)
    (t : Γ(X.S,V)) [Nonempty (X.S.basicOpen t)] (h : FiniteOn a D (X.S.basicOpen t)) :
    ∃ G : Set (Polynomial Y.F), G.Finite ∧ G ⊆ SectionAlgebra a.f D V ∧
      ∀ B : Subring (Polynomial Y.F), (∀ u, scalar a V u ∈ B) → G ⊆ B →
        ∀ s ∈ SectionAlgebra a.f D V, ∃ n : ℕ, scalar a V t ^ n * s ∈ B := by
  have := preimageNonempty a V
  have := preimageNonempty a (X.S.basicOpen t)
  obtain ⟨S,hS,hS',he⟩ := h
  choose n hn using fun s : S => clearPoly hy t s (hS' s.property)
  let G (s : S) := scalar a V t ^ n s * s.val
  have := hS.fintype
  refine ⟨Set.range G, Set.finite_range G, ?_, fun B hb hg s hs => ?_⟩
  · rintro _ ⟨s,rfl⟩
    exact hn s
  have hloc : s ∈ SectionAlgebra a.f D (X.S.basicOpen t) := by
    intro m
    exact (hs m).imp_right fun hm P hp => hm P (X.S.basicOpen_le t hp)
  rw [he] at hloc
  let B' := saturate B (scalar a V t) (hb t)
  have hle : Subring.closure (Set.range (scalar a (X.S.basicOpen t)) ∪ S) ≤ B' := by
    apply Subring.closure_le.mpr
    rintro _ (⟨b,rfl⟩|hw)
    · obtain ⟨m, u, hu⟩ := scalarRestrict (a := a) hV t b
      exact ⟨m, hu.symm ▸ hb u⟩
    · exact ⟨n ⟨_,hw⟩, hg ⟨⟨_,hw⟩, rfl⟩⟩
  exact hle hloc

private theorem finiteOfLocal (hy : IsNormal Y.S) (hV : IsAffineOpen V)
    (h : ∀ x : V, ∃ (t : Γ(X.S,V)) (hx : x.val ∈ X.S.basicOpen t),
      letI : Nonempty (X.S.basicOpen t) := ⟨⟨x.val,hx⟩⟩
      FiniteOn a D (X.S.basicOpen t)) : FiniteOn a D V := by
  have := preimageNonempty a V
  choose t ht hloc using h
  have ne (x : V) : Nonempty (X.S.basicOpen (t x)) := ⟨⟨x.val, ht x⟩⟩
  choose G hG hG' hg using fun x =>
    letI := ne x
    localGenerators hy hV (t x) (hloc x)
  obtain ⟨S,hS⟩ := hV.isCompact.elim_finite_subcover
    (fun x => (X.S.basicOpen (t x) : Set X.S)) (fun x => (X.S.basicOpen (t x)).isOpen)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,ht _⟩)
  let A := ⋃ x ∈ S, G x
  let B := Subring.closure (Set.range (scalar a V) ∪ A)
  have ha : A ⊆ SectionAlgebra a.f D V := by
    intro s hs
    obtain ⟨x,_,hx⟩ := Set.mem_iUnion₂.mp hs
    exact hG' x hx
  have hb (u) : scalar a V u ∈ B := Subring.subset_closure (.inl ⟨u,rfl⟩)
  refine ⟨A, S.finite_toSet.biUnion (fun x _ => hG x), ha, Set.Subset.antisymm ?_ ?_⟩
  · intro s hs
    let I := clearingIdeal (scalar a V) B hb s
    have hI : Ideal.span (I : Set Γ(X.S,V)) = ⊤ := by
      apply hV.self_le_iSup_basicOpen_iff.mp
      intro x hx
      obtain ⟨y, hyS, hy'⟩ := Set.mem_iUnion₂.mp (hS hx)
      have hsub : G y ⊆ B := fun u hu =>
        Subring.subset_closure (.inr (Set.mem_iUnion₂.mpr ⟨y,hyS,hu⟩))
      obtain ⟨n, hn⟩ := hg y B hb hsub s hs
      have hi : (t y)^(n+1) ∈ I := by
        change scalar a V _ * s ∈ B
        rw [map_pow, pow_succ', mul_assoc]
        exact B.mul_mem (hb _) hn
      refine Opens.mem_iSup.mpr ⟨⟨_, hi⟩, ?_⟩
      change x ∈ X.S.basicOpen ((t y)^(n+1))
      rwa [Scheme.basicOpen_pow _ _ (Nat.succ_pos n)]
    rw [Ideal.span_eq] at hI
    have h1 : (1 : Γ(X.S,V)) ∈ I := by rw [hI]; trivial
    change scalar a V 1 * s ∈ B at h1
    rw [map_one,one_mul] at h1
    exact h1
  · change B ≤ BCHM.Residues.sections hy a.f D V
    apply Subring.closure_le.mpr
    rintro _ (⟨u,rfl⟩|hu)
    · rw [scalarEq, ← monomial_zero_left]
      exact BCHM.Residues.monoMem (BCHM.Residues.scalarSection _)
    exact ha hu

theorem glue (hy : IsNormal Y.S) (a : Modification Y X) (D : Divisor Y)
    (h : ∀ x : X.S, ∃ U : X.S.Opens, x ∈ U ∧ LocalFG a.f D U) :
    FinitelyGeneratedOver a.f D := by
  intro V hne
  have : Nonempty V.val := by
    obtain ⟨y,hy⟩ := Classical.choice hne
    exact ⟨⟨a.f y,hy⟩⟩
  suffices h' : FiniteOn a D V.val by
    have he : scalar a V.val =
        fun u => C (Y.S.germToFunctionField _ (a.f.app V.val u)) := funext (scalarEq a _)
    unfold FiniteOn at h'
    rw [he] at h'
    exact h'
  apply finiteOfLocal hy V.property
  intro x
  obtain ⟨U, hx, hh⟩ := h x.val
  obtain ⟨t, ht, hx'⟩ := V.property.exists_basicOpen_le (V := U) ⟨_,hx⟩ x.property
  have : Nonempty (X.S.basicOpen t) := ⟨⟨x.val, hx'⟩⟩
  have := preimageNonempty a (X.S.basicOpen t)
  refine ⟨t, hx', ?_⟩
  have he : scalar a (X.S.basicOpen t) =
      fun u => C (Y.S.germToFunctionField _ (a.f.app (X.S.basicOpen t) u)) :=
    funext (scalarEq a _)
  change FiniteOn _ _ _
  unfold FiniteOn
  rw [he]
  exact hh ⟨_, V.property.basicOpen t⟩ ht

theorem topNonempty (π : Y.S ⟶ X.S) : Nonempty (π ⁻¹ᵁ (⊤ : X.S.Opens)) :=
  ⟨⟨genericPoint Y.S, trivial⟩⟩

attribute [local instance] topNonempty

/-- The homogeneous generators over the affine base work on every affine
open. Test generation using the ideal of scalars clearing a given section. -/
theorem ofTop (hy : IsNormal Y.S) (a : Modification Y X) (D : Divisor Y) [IsAffine X.S]
    (h : ∃ G : Set (Polynomial Y.F), G.Finite ∧ G ⊆ SectionAlgebra a.f D ⊤ ∧
      SectionAlgebra a.f D ⊤ =
        (Subring.closure (Set.range (fun b : Γ(X.S,⊤) =>
          C (BCHM.Residues.scalar a.f ⊤ b)) ∪ G) : Set (Polynomial Y.F))) :
    FinitelyGeneratedOver a.f D := by
  obtain ⟨G,hG,hG',he⟩ := h
  intro V hne
  have : Nonempty V.val := by
    obtain ⟨y,hy⟩ := Classical.choice hne
    exact ⟨⟨a.f y,hy⟩⟩
  have eq : scalar a V.val =
      fun u => C (Y.S.germToFunctionField _ (a.f.app V.val u)) := funext (scalarEq a _)
  suffices h' : FiniteOn a D V.val by
    unfold FiniteOn at h'
    rw [eq] at h'
    exact h'
  let B := Subring.closure (Set.range (scalar a V.val) ∪ G)
  have hb (u) : scalar a V.val u ∈ B := Subring.subset_closure (.inl ⟨u,rfl⟩)
  let res := X.S.presheaf.map (homOfLE (show V.val ≤ ⊤ from le_top)).op
  have ht (t : Γ(X.S,⊤)) : scalar a V.val (res t) = scalar a ⊤ t :=
    congrArg (fun z => C (a.pull z)) (TopCat.Presheaf.germ_res_apply _ _ _ _ _)
  have hle : SectionAlgebra a.f D ⊤ ⊆ B := by
    rw [he]
    apply Subring.closure_le.mpr
    rintro _ (⟨t,rfl⟩|hu)
    · have hmem := hb (res t)
      rw [ht, scalarEq] at hmem
      exact hmem
    exact Subring.subset_closure (.inr hu)
  have hg : G ⊆ SectionAlgebra a.f D V.val :=
    fun _ hg m => (hG' hg m).imp_right fun h P _ => h P trivial
  refine ⟨G, hG, hg, Set.Subset.antisymm ?_ ?_⟩
  · intro s hs
    let I := clearingIdeal (scalar a V.val) B hb s
    have hI : Ideal.span (I : Set Γ(X.S,V.val)) = ⊤ := by
      apply V.property.self_le_iSup_basicOpen_iff.mp
      intro x hx
      obtain ⟨t, ht', hxt⟩ := (isAffineOpen_top X.S).exists_basicOpen_le
        (V := V.val) ⟨x,hx⟩ trivial
      have : Nonempty (X.S.basicOpen t) := ⟨⟨x,hxt⟩⟩
      have := preimageNonempty a (X.S.basicOpen t)
      obtain ⟨n, hn⟩ := clearPoly (a := a) (D := D) hy t s
        (fun m => (hs m).imp_right fun h P hp => h P (ht' hp))
      have hi : (res t)^(n+1) ∈ I := by
        change scalar a V.val _ * s ∈ B
        rw [map_pow, pow_succ', mul_assoc, ht]
        exact B.mul_mem (by rw [← ht]; exact hb _) (hle hn)
      refine Opens.mem_iSup.mpr ⟨⟨_, hi⟩, ?_⟩
      change x ∈ X.S.basicOpen ((res t)^(n+1))
      unfold res
      rwa [Scheme.basicOpen_pow _ _ (Nat.succ_pos n), Scheme.basicOpen_res, inf_eq_right.mpr ht']
    rw [Ideal.span_eq] at hI
    have h1 : (1 : Γ(X.S,V.val)) ∈ I := by rw [hI]; trivial
    change scalar a V.val 1 * s ∈ B at h1
    rw [map_one,one_mul] at h1
    exact h1
  · change B ≤ BCHM.Residues.sections hy a.f D V.val
    apply Subring.closure_le.mpr
    rintro _ (⟨u,rfl⟩|hu)
    · rw [scalarEq, ← monomial_zero_left]
      exact BCHM.Residues.monoMem (BCHM.Residues.scalarSection _)
    exact hg hu

end BCHM.Comparison.FiniteCover
end
end
