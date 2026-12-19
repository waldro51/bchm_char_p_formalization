module

public import BCHM.Session2.Residues
public import BCHM.Session2.FiniteCover
public import BCHM.Session5.Generation
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Leading sections. On the target choose the generating frame from the
actual image, before applying the valuative finite-module argument of
Session 5. A difference with zero leading coefficient loses one copy of
the original prime. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Leading
open BCHM.Residues
attribute [local instance] FiniteCover.topNonempty
variable {k : Type u} [Field k] {X U Y Z : Variety k} {r : ℕ}
  {π : Z.S ⟶ U.S} {H : Divisor Z}

section
variable {D : Divisor Z} {V : Z.S.Opens}
-- The local and compact frame arguments of Session5.SectionCharts,
-- retaining membership of the distinguished generators in S.
private theorem localFrame (hx : IsNormal Z.S) (S : ℕ → Set Z.F) (h : ∀ x ∈ V, ∃ b ∈ S r, GeneratesAt D r b x) (j : ℕ) (x : V) :
    ∃ (A : Z.S.Opens) (t b : Z.F), x.val ∈ A ∧ t ∈ S r ∧
      ∀ y ∈ A, ∀ (a : ℕ) (f : Z.F), IsSection D V (a*r+j) f →
        ∃ s : Z.S.presheaf.stalk y,
          f = algebraMap (Z.S.presheaf.stalk y) Z.S.functionField s * t^a * b := by
  obtain ⟨t, ht, ht0, L, hl, he⟩ := h x.val x.property
  obtain ⟨A, hA, hxa, hal⟩ := exists_isAffineOpen_mem_and_subset
    (show x.val ∈ V ⊓ L from ⟨x.property,hl⟩)
  obtain ⟨d, hd, hb⟩ := clearDivisor hx hA D j
  refine ⟨A, t, d⁻¹, hxa, ht, fun y hy a f hf => ?_⟩
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  have hr (P : Prime Z) (hp : P.val ∈ A) : 0 ≤ ord P (f*d/t^a) := by
    have h₁ := (unroundedSectionTest D V (a*r+j) f hf0).mp hf P (hal hp).1
    have h₂ := he P (hal hp).2
    have h₃ := hb P hp
    have hi : - (ord P f - (a : ℤ) * ord P t) ≤ ⌊(j : ℝ) * D P⌋ := by
      rw [Int.le_floor, Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      have e : (r:ℝ)*D P = -(ord P t : ℝ) := by linarith
      rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, e] at h₁
      linarith
    unfold ord at *
    rw [Scheme.ord_div _ (mul_ne_zero hf0 hd) (pow_ne_zero _ ht0), Scheme.ord_mul hf0 hd, Scheme.ord_pow]
    omega
  have : Nonempty A := ⟨⟨y,hy⟩⟩
  obtain ⟨s,hs,_⟩ := regularInCodimensionOne hx A _ hr
  refine ⟨Z.S.presheaf.germ A y hy s, ?_⟩
  rw [Z.S.algebraMap_germ_eq_germToFunctionField hy, hs, div_mul_cancel₀ _ (pow_ne_zero _ ht0),
    mul_assoc, mul_inv_cancel₀ hd, mul_one]

private theorem finiteFrame (hx : IsNormal Z.S) (S : ℕ → Set Z.F) (h : ∀ x ∈ V, ∃ b ∈ S r, GeneratesAt D r b x) (j : ℕ) :
    ∃ (T B : Set Z.F), T.Finite ∧ B.Finite ∧ (∀ t ∈ T, t ∈ S r) ∧
      ∀ y ∈ V, ∃ t ∈ T, ∃ b ∈ B, ∀ (a : ℕ) (f : Z.F), IsSection D V (a*r+j) f →
        ∃ s : Z.S.presheaf.stalk y,
          f = algebraMap (Z.S.presheaf.stalk y) Z.S.functionField s * t^a * b := by
  choose A t b ha ht he using localFrame hx S h j
  have := Z.compact
  have : AlgebraicGeometry.IsNoetherian Z.S := ⟨⟩
  obtain ⟨s, hs⟩ := (NoetherianSpace.isCompact (V : Set Z.S)).elim_finite_subcover
    (fun x => (A x : Set Z.S)) (fun x => (A x).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩, ha _⟩)
  refine ⟨t '' s, b '' s, s.finite_toSet.image _, s.finite_toSet.image _, ?_, fun y hy => ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact ht x
  · obtain ⟨x,hx',hm⟩ := Set.mem_iUnion₂.mp (hs hy)
    exact ⟨_, ⟨x,hx',rfl⟩, _, ⟨x,hx',rfl⟩, he x y hm⟩


end

theorem eventualProducts [IsAffine U.S] (hπ : ProjectiveOver π) (hx : IsNormal Z.S)
    (S : ℕ → Set Z.F) (hz : ∀ m, 0 ∈ S m)
    (ha : ∀ m, ∀ x ∈ S m, ∀ y ∈ S m, x+y ∈ S m)
    (hs : ∀ m, ∀ c : Γ(U.S,⊤), ∀ x ∈ S m, scalar π ⊤ c * x ∈ S m)
    (hm : ∀ i m, ∀ x ∈ S i, ∀ y ∈ S m, x*y ∈ S (i+m))
    (hu : ∀ m, S m ⊆ Sections (m • H))
    (h : ∀ x : Z.S, ∃ b ∈ S r, GeneratesAt H r b x) (j : ℕ) :
    ∃ N : ℕ, ∀ a ≥ N, ∀ x ∈ S ((a+1)*r+j), products (S r) (S (a*r+j)) x := by
  let W : U.S.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  have : Nonempty (π ⁻¹ᵁ W.1) := FiniteCover.topNonempty _
  let := baseAlgebra π W
  have := isProper_of_isProjectiveMorphism π hπ.1
  have := affineNagata U W
  have : Algebra.EssFiniteType Γ(U.S,W.1) Z.F := finiteField hπ W
  obtain ⟨T,B,ht,hb,ht',he⟩ := finiteFrame (V := π ⁻¹ᵁ W.1) hx S (fun x _ => h x) j
  have hfg : (Submodule.span (weight Γ(U.S,W.1) T) (progression S r j)).FG := by
    apply finiteProgression Γ(U.S,W.1) S r j T B ht hb
    intro L _ i V y z hc hT hB a x hx'
    obtain ⟨p,hp,hr⟩ := centre π W i V hc
    obtain ⟨t,ht,b,hb,h⟩ := he p hp
    obtain ⟨s,rfl⟩ := h a x (sectionOn.mpr (fun y _ => hu _ hx' y))
    rw [map_mul, map_mul, map_pow]
    convert mul_mem (mul_mem (hr s) (pow_mem (hT _ ht) a)) (hB _ hb) using 1
    rw [mul_pow]
    ring
  exact (periodData Γ(U.S,W.1) S hz ha hs hm r j (fun _ h => ht' _ h) hfg).2

structure Data (a : Modification X U) (P : Divisor X) (Z : Variety k) where
  π : Z.S ⟶ U.S
  projective : ProjectiveOver π
  normal : IsNormal Z.S
  H : Divisor Z
  lead : ℕ → X.F → Z.F → Prop
  existsLead : ∀ n, ∀ f ∈ Sections (n • P), ∃ z, lead n f z
  zero : ∀ n, lead n 0 0
  add : ∀ n f g b c, lead n f b → lead n g c → lead n (f+g) (b+c)
  mul : ∀ i j f g b c, lead i f b → lead j g c → lead (i+j) (f*g) (b*c)
  scalars : ∀ c : Γ(U.S,⊤), lead 0 (scalar a.f ⊤ c) (scalar π ⊤ c)
  upper : ∀ n, ∀ f ∈ Sections (n • P), ∀ b, lead n f b → b ∈ Sections (n • H)
  t : X.F
  sect : t ∈ Sections P
  difference : ∀ n, ∀ f ∈ Sections ((n+1) • P), ∀ g ∈ Sections ((n+1) • P),
    ∀ b, lead (n+1) f b → lead (n+1) g b →
      ∃ z ∈ Sections (n • P), f = g + t*z

variable {a : Modification X U} {P : Divisor X}
namespace Data
variable (R : Data a P Z)

def image (n : ℕ) : Set Z.F := {b | ∃ f ∈ Sections (n • P), R.lead n f b}

private theorem threshold [IsAffine U.S] (hx : IsNormal X.S)
    (h : ∀ x : Z.S, ∃ b ∈ R.image r, GeneratesAt R.H r b x) (hr : 0 < r) :
    ∃ N : ℕ, r ≤ N ∧ ∀ n > N, ∃ l : ℕ, n = r+l ∧
      ∀ b ∈ R.image n, products (R.image r) (R.image l) b := by
  have hz (n) : 0 ∈ R.image n := ⟨0, fun _ => .inl rfl, R.zero n⟩
  have ha (n) : ∀ x ∈ R.image n, ∀ y ∈ R.image n, x+y ∈ R.image n := by
    rintro x ⟨f,hf,hf'⟩ y ⟨g,hg,hg'⟩
    refine ⟨f+g, fun y => ?_, R.add n _ _ _ _ hf' hg'⟩
    have hn : Local (n • P) y (-g) := by simpa [Local,ord] using hg y
    simpa using localSub hx (hf y) hn
  have hm (i j) : ∀ x ∈ R.image i, ∀ y ∈ R.image j, x*y ∈ R.image (i+j) := by
    rintro x ⟨f,hf,hf'⟩ y ⟨g,hg,hg'⟩
    exact ⟨f*g, fun y => by rw [add_smul]; exact localMul (hf y) (hg y), R.mul _ _ _ _ _ _ hf' hg'⟩
  have hs (n) (c : Γ(U.S,⊤)) (x) (h : x ∈ R.image n) : scalar R.π ⊤ c * x ∈ R.image n := by
    have hc : scalar R.π ⊤ c ∈ R.image 0 :=
      ⟨_, fun y => sectionOn.mp (scalarSection (D := P) (a.f.app ⊤ c)) y trivial, R.scalars c⟩
    simpa only [zero_add] using hm 0 n _ hc x h
  have hu (n) : R.image n ⊆ Sections (n • R.H) := by
    rintro b ⟨f,hf,h⟩
    exact R.upper n _ hf _ h
  choose N hN using fun j : Fin r =>
    eventualProducts R.projective R.normal R.image hz ha hs hm hu h j.val
  let M := Finset.univ.sup N
  refine ⟨(M+1)*r, Nat.le_mul_of_pos_left _ (Nat.succ_pos _), fun n hn => ?_⟩
  let j : Fin r := ⟨n % r,Nat.mod_lt _ hr⟩
  have hq : M+1 ≤ n / r := (Nat.le_div_iff_mul_le hr).mpr hn.le
  have hj : N j ≤ M := Finset.le_sup (Finset.mem_univ j)
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show n / r ≠ 0 by omega)
  have he : n = (l+1)*r+j.val := by
    rw [← Nat.succ_eq_add_one, ← hl, Nat.mul_comm]
    exact (Nat.div_add_mod n r).symm
  refine ⟨l*r+j.val, by rw [he]; ring, ?_⟩
  rw [he]
  exact hN j l (by omega)

private theorem liftProducts (hx : IsNormal X.S) (B : Subring (Polynomial X.F))
    {r l : ℕ} (hr : ∀ f ∈ Sections (r • P), monomial r f ∈ B)
    (hl : ∀ f ∈ Sections (l • P), monomial l f ∈ B)
    {b : Z.F} (hb : products (R.image r) (R.image l) b) :
    ∃ g ∈ Sections ((r+l) • P), R.lead (r+l) g b ∧ monomial (r+l) g ∈ B := by
  obtain ⟨m,u,v,h,rfl⟩ := hb
  suffices h' : ∀ s : Finset (Fin m), ∃ g ∈ Sections ((r+l) • P),
      R.lead (r+l) g (∑ i ∈ s, u i * v i) ∧ monomial (r+l) g ∈ B from h' _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => .inl rfl, by rw [Finset.sum_empty]; exact R.zero _,
      by rw [map_zero]; exact B.zero_mem⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,hf'⟩ := (h i).1
    obtain ⟨g,hg,hg'⟩ := (h i).2
    obtain ⟨z,hz,hz',hm⟩ := ih
    rw [Finset.sum_insert hi]
    refine ⟨f*g+z, fun y => ?_, R.add _ _ _ _ _ (R.mul _ _ _ _ _ _ hf' hg') hz', ?_⟩
    · have hn : Local ((r+l) • P) y (-z) := by simpa [Local,ord] using hz y
      have hp : Local ((r+l) • P) y (f*g) := by
        rw [add_smul]
        exact localMul (hf y) (hg y)
      simpa using localSub hx hp hn
    · rw [map_add, ← monomial_mul_monomial]
      exact B.add_mem (B.mul_mem (hr _ hf) (hl _ hg)) hm

theorem finite [IsAffine U.S] (hx : IsNormal X.S) (hr : 0 < r)
    (h : ∀ x : Z.S, ∃ b ∈ R.image r, GeneratesAt R.H r b x) :
    FinitelyGeneratedOver a.f P := by
  obtain ⟨N,hrN,hN⟩ := R.threshold hx h hr
  let V : U.S.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have : Nonempty (a.f ⁻¹ᵁ V.1) := FiniteCover.topNonempty _
  have fixed' : fixed a.f P ⊤ := fun m =>
    (generation a.projective hx V (frameZero P _) m).1
  choose n G hG hgen using fun i : Fin (N+1) =>
    fixedMonomials (r := 1) fixed' i.val
  let A := ⋃ i, Set.range (G i)
  let S := Set.range (fun c : Γ(U.S,⊤) => C (scalar a.f ⊤ c))
  let B := Subring.closure (S ∪ A)
  have hsmall (m : ℕ) (hm : m ≤ N) (f : X.F) (hf : f ∈ Sections (m • P)) :
      monomial m f ∈ B := by
    let i : Fin (N+1) := ⟨m, Nat.lt_succ_of_le hm⟩
    exact hgen i B.toAddSubmonoid
      (fun j => Subring.subset_closure (.inr (Set.mem_iUnion.mpr ⟨i,j,rfl⟩)))
      (fun c y hy => B.mul_mem (Subring.subset_closure (.inl ⟨c,rfl⟩)) hy)
      f (sectionOn.mpr fun y _ => hf y)
  have hmono (m : ℕ) : ∀ f ∈ Sections (m • P), monomial m f ∈ B := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro f hf
      by_cases hm : m ≤ N
      · exact hsmall _ hm _ hf
      obtain ⟨l,he,hprod⟩ := hN m (by omega)
      obtain ⟨b,hb⟩ := R.existsLead _ _ hf
      obtain ⟨g,hg,hg',hgm⟩ := R.liftProducts hx B (hsmall r hrN) (ih l (by omega))
        (hprod b ⟨f,hf,hb⟩)
      rw [← he] at hg hg' hgm
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨z,hz,rfl⟩ := R.difference m _ hf _ hg _ hb hg'
        rw [map_add]
        apply B.add_mem hgm
        rw [Nat.add_comm m 1, ← monomial_mul_monomial]
        exact B.mul_mem (hsmall 1 (by omega) _ (by simpa using R.sect))
          (ih m (Nat.lt_succ_self _) _ hz)
  have ha : A ⊆ SectionAlgebra a.f P ⊤ := by
    intro s hs
    obtain ⟨i,j,rfl⟩ := Set.mem_iUnion.mp hs
    exact (hG _ _).1
  have hs : S ⊆ SectionAlgebra a.f P ⊤ := by
    rintro _ ⟨c,rfl⟩
    change C (scalar a.f ⊤ c) ∈ _
    rw [← monomial_zero_left]
    exact monoMem (scalarSection _)
  apply FiniteCover.ofTop hx a P
  refine ⟨A, Set.finite_iUnion (fun i => Set.finite_range (G i)), ha,
    Set.Subset.antisymm ?_ (show B ≤ sections hx a.f P ⊤ from
      Subring.closure_le.mpr (Set.union_subset hs ha))⟩
  intro s h
  rw [as_sum_support s]
  exact B.sum_mem fun m _ => hmono m _ (fun x => sectionOn.mp (h m) x trivial)

end Data

end BCHM.Comparison.Leading
end
end
