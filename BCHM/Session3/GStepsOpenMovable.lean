module

public import BCHM.Session3.GStepsOpenSections
import BCHM.Session4.Mobile
import BCHM.Session5.Relative
import BCHM.Session1.RealDegree

/-!
# Movable extensions of real ample divisors on small models

The positivity convention for a real ample divisor already presents
it as a finite positive sum of ample Cartier divisors. Lift each
summand separately using one common base twist for its generators.
This avoids a rational approximation of the strict transform.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SmallModels
open Session1 Session3.Open
variable {k : Type u} [Field k] {X Y W U V : Variety k}
    {π : X.S ⟶ W.S} {ρ : Y.S ⟶ V.S}

theorem extend_integral (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (hρ : ProjectiveOver ρ) (hy : IsNormal Y.S)
    (φ : BirationalContraction ρ) (hs : SmallMap φ)
    (A : Divisor φ.Y) (ha : Cartier A) :
    ∃ D : Divisor X, IntegralDiv D ∧ TransformsTo φ (divisor i D) A := by
  let ψ : BirationalContraction φ.ρ :=
    ⟨Y,hy,ρ,hρ,φ.W,φ.normalW,φ.b,φ.a,φ.overBase.symm,hs⟩
  obtain ⟨G,hG,-⟩ := transformUnique φ.normal ψ A
  let D := G.embDomain (prime i)
  have eq (P : Prime Y) : D (prime i P) = G P := Finsupp.embDomain_apply_self _ _ _
  refine ⟨D,?_,fun E P Q hp hq => ((hG E Q P hq hp).symm.trans (eq P).symm)⟩
  intro P
  by_cases h : P ∈ Set.range (prime i)
  · obtain ⟨R,rfl⟩ := h
    obtain ⟨E,hE⟩ := (φ.a.primeOver hy R).exists
    let Q : Prime φ.Y := ⟨_,hs E (by rw [hE,R.property])⟩
    rw [eq,hG E Q R rfl hE]
    exact coeff_integer ha Q
  · exact ⟨0,by simp [D,Finsupp.embDomain_of_notMem_range _ _ _ h]⟩

variable [IsAlgClosed k] {z : U.S}

/-- Input for the horizontal-to-global step. In the application it is
the removal of fixed primes away from a retained point. -/
def Removing (π : X.S ⟶ W.S) (f : W.S ⟶ U.S) (z : U.S) : Prop :=
  ∀ D : Divisor X, IntegralDiv D → ∀ F : Finset X.F, F.Nonempty → 0 ∉ F →
    (∀ P : Prime X, (π ≫ f) P.val ⤳ z →
      IsLeast {z : ℝ | ∃ t ∈ F, z = D P + ord P t} 0) →
    ∃ G : Divisor X, IntegralDiv G ∧ NumEq π D G ∧
      ∀ P : Prime X, IsLeast {z : ℝ | ∃ t ∈ F, z = G P + ord P t} 0

/-- The argument of Graphs.removeFixed only uses numerical triviality
for a fixed prime whose image closure misses the retained point. -/
theorem remove_away (π : X.S ⟶ W.S) (f : W.S ⟶ U.S)
    (hx : IsNormal X.S) (hf : QFactorial X)
    (hz : ∀ P : Prime X, ¬ (π ≫ f) P.val ⤳ z → NumEq π P.divisor 0) : Removing π f z := by
  intro D _ F he _ hh
  choose t ht hmin using fun P : Prime X =>
    Finset.exists_min_image F (fun g => D P + (ord P g : ℝ)) he
  let m (P : Prime X) := D P + (ord P (t P) : ℝ)
  have hs : (Function.support m).Finite := by
    apply (D.support.finite_toSet.union (F.finite_toSet.biUnion
      fun g _ => finiteOrderSupport (X := X) g)).subset
    intro P hp
    by_contra h
    have hD : D P = 0 := Finsupp.notMem_support_iff.mp (fun h' => h (.inl h'))
    have hO : ord P (t P) = 0 := by
      by_contra h'
      exact h (.inr (Set.mem_biUnion (ht P) h'))
    exact hp (by simp [m, hD, hO])
  let H : Divisor X := Finsupp.ofSupportFinite m hs
  have hH (P : Prime X) : H P = m P := rfl
  have least (P : Prime X) :
      IsLeast {z : ℝ | ∃ t ∈ F, z = D P + ord P t} (H P) := by
    refine ⟨⟨t P, ht P, rfl⟩, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact hmin P g hg
  refine ⟨D - H, ?_, ?_, ?_⟩
  · intro P
    exact ⟨- ord P (t P), by simp [hH, m]⟩
  · rw [NumEq, sub_sub_cancel]
    refine ⟨realCartierOfFactorial hf _, fun C hv => ?_⟩
    have hsum : H = ∑ P ∈ H.support, H P • P.divisor := by
      simp only [Prime.divisor, Finsupp.smul_single, smul_eq_mul, mul_one]
      exact H.sum_single.symm
    conv_lhs => rw [hsum]
    rw [BCHM.Session1.degree_sum hx C _ _ (fun _ => realCartierOfFactorial hf _)]
    apply Finset.sum_eq_zero
    intro P hP
    have h0 := (hz P (fun e =>
      Finsupp.mem_support_iff.mp hP ((least P).unique (hh P e)))).2 C hv
    rw [sub_zero] at h0
    rw [BCHM.Session1.degree_smul hx C (realCartierOfFactorial hf _), h0, mul_zero]
  · intro P
    refine ⟨⟨t P, ht P, by simp [hH, m]⟩, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    rw [Finsupp.sub_apply, sub_add_eq_add_sub]
    exact sub_nonneg.mpr ((least P).2 ⟨g, hg, rfl⟩)

private theorem extend_mobile (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hf : QFactorial X)
    (c : CartierCoordinates π) (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (j : V.S ⟶ W.S) [IsAffineHom j] (he : i ≫ π = ρ ≫ j) (hρ : ProjectiveOver ρ)
    (hy : IsNormal Y.S) (φ : BirationalContraction ρ) (hs : SmallMap φ)
    (f : W.S ⟶ U.S) (rem : Removing π f z)
    (horiz : ∀ P : Prime X, (π ≫ f) P.val ⤳ z → P.val ∈ Set.range i)
    (A : Divisor φ.Y) (ha : AmpleCartier φ.ρ A) :
    ∃ (D G : Divisor X) (r : ℝ), TransformsTo φ (divisor i D) A ∧
      IsMobile π G ∧ 0 ≤ r ∧ c.coord D = r • c.coord G := by
  obtain ⟨D,hD,hT⟩ := extend_integral i hρ hy φ hs A ha.1
  obtain ⟨m,hm,hg⟩ := Directed.ample_multiple φ.normal A ha
  have ht : TransformsTo φ (divisor i (m • D)) (m • A) := by
    intro E P Q hp hq
    rw [Finsupp.smul_apply,hT E P Q hp hq,coeff,coeff,Finsupp.smul_apply]
  obtain ⟨M,N,F,hM,hF,hn,hmin⟩ := sections_on_open hx hy i j he φ hs hg ht
  have hint : IntegralDiv (m • D + N • M) := by
    intro P
    obtain ⟨a,ha⟩ := hD P
    obtain ⟨b,hb⟩ := coeff_integer hM.1 P
    exact ⟨m*a+N*b,by simp [ha,hb,nsmul_eq_mul]⟩
  obtain ⟨G,hG,hnum,hmin'⟩ := rem _ hint F hF hn (by
    intro P hP
    obtain ⟨y,hy'⟩ := horiz P hP
    let Q : Prime Y := ⟨y,by rw [← coheight_eq_of_isOpenImmersion i,hy',P.property]⟩
    have eq : prime i Q = P := Subtype.ext hy'
    rw [← eq]
    exact hmin Q)
  have num (D : Divisor X) := realCartierOfFactorial hf D
  have hM0 := (c.detects _ _ (num _) (num _)).mp
    (numericalOfLinear _ hπ hx _ _ (RelLinEq.ofTwist hM))
  have heq := (c.detects _ _ (num _) (num _)).mp hnum
  rw [map_add,map_nsmul,map_nsmul,hM0,map_zero,smul_zero,add_zero,
    ← Nat.cast_smul_eq_nsmul ℝ] at heq
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine ⟨D,G,(m:ℝ)⁻¹,hT,mobile π G (hf _ hG) F hn hmin',(inv_pos.mpr hm').le,?_⟩
  rw [← heq,inv_smul_smul₀ hm'.ne']

private theorem horizontal_coords (hf : QFactorial X) (c : CartierCoordinates π)
    (f : W.S ⟶ U.S) (hz : ∀ P : Prime X, ¬ (π ≫ f) P.val ⤳ z →
      NumEq π P.divisor 0)
    (D G : Divisor X) (h : ∀ P : Prime X, (π ≫ f) P.val ⤳ z → D P = G P) :
    c.coord D = c.coord G := by
  let H := D - G
  have hsum : H = ∑ P ∈ H.support, H P • P.divisor := by
    simp only [Prime.divisor,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact H.sum_single.symm
  rw [← sub_eq_zero,← map_sub]
  change c.coord H = 0
  rw [hsum,map_sum]
  refine Finset.sum_eq_zero fun P hp => ?_
  have hP : ¬ (π ≫ f) P.val ⤳ z := fun e =>
    Finsupp.mem_support_iff.mp hp (sub_eq_zero.mpr (h P e))
  have hn := (c.detects _ _ (realCartierOfFactorial hf _) realZero).mp (hz P hP)
  rw [map_smul,hn,map_zero,smul_zero]

/-- Every extension of the strict transform is movable over the fixed
base. The complement of the chosen open need not be fixed for different
models, but its vertical primes must have numerically trivial class. -/
theorem movable_open (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hf : QFactorial X)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (j : V.S ⟶ W.S) [IsAffineHom j]
    (he : i ≫ π = ρ ≫ j) (hρ : ProjectiveOver ρ)
    (hy : IsNormal Y.S) (φ : BirationalContraction ρ) (hs : SmallMap φ)
    (f : W.S ⟶ U.S) (rem : Removing π f z)
    (hz : ∀ P : Prime X, ¬ (π ≫ f) P.val ⤳ z → NumEq π P.divisor 0)
    (horiz : ∀ P : Prime X, (π ≫ f) P.val ⤳ z → P.val ∈ Set.range i)
    {D : Divisor X} {A : Divisor φ.Y} (ha : Ample φ.ρ A)
    (ht : TransformsTo φ (divisor i D) A) : Movable π D := by
  obtain ⟨c⟩ := numericalLattice π hπ hx
  obtain ⟨n,a,B,hB,rfl⟩ := ha
  choose L G r hl hg hr heq using fun s => extend_mobile hπ hx hf c i j he hρ hy φ hs f rem
    horiz (B s) (hB s).2
  have eq : c.coord D = c.coord (∑ s, a s • L s) := by
    refine horizontal_coords hf c f hz _ _ fun P hp => ?_
    obtain ⟨y,hy'⟩ := horiz P hp
    let Q : Prime Y := ⟨y,by rw [← coheight_eq_of_isOpenImmersion i,hy',P.property]⟩
    have hP : prime i Q = P := Subtype.ext hy'
    obtain ⟨E,hE⟩ := (φ.a.primeOver hy Q).exists
    let R : Prime φ.Y := ⟨_,hs E (by rw [hE,Q.property])⟩
    rw [← hP,← show (∑ s, a s • B s) R = D (prime i Q) from ht E Q R hE rfl]
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply]
    exact Finset.sum_congr rfl fun s _ => by rw [hl s E Q R hE rfl,coeff]
  refine ⟨realCartierOfFactorial hf _,fun H hH => ?_⟩
  obtain ⟨m,b,F,hF,rfl⟩ := hH
  refine ⟨n+1+(m+1),Fin.append (fun s => a s * r s) b,Fin.append G F,?_,
    (c.detects _ _ (realCartierOfFactorial hf _) (realCartierOfFactorial hf _)).mpr ?_⟩
  · intro l
    induction l using Fin.addCases with
    | left s => simpa using And.intro (mul_nonneg (hB s).1.le (hr s)) (hg s)
    | right s => simpa using And.intro (hF s).1.le (Session4.mobileAmple hx (hF s).2)
  rw [Fin.sum_univ_add (a := n+1) (b := m+1)]
  simp only [Fin.append_left,Fin.append_right,map_add,eq,map_sum,map_smul,heq,mul_smul]

end BCHM.Graphs.SmallModels
end
