module

public import BCHM.Session3.OpenDiscrepancy
public import BCHM.Session3.GStepsMovable
import BCHM.Session5.GlobalFrames
import BCHM.Session4.Mobile
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-!
# Lifting a finite moving system from an open small model

Choose the base twist on the fixed variety. The same local frames on
the open small model clear poles there. After taking finitely many
sections we transport them to rational functions on the fixed variety.
The resulting system has no fixed component on the common open.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.SmallModels
open Session1 Session5 Session3.Open
variable {k : Type u} [Field k] {X Y W U V : Variety k}
    {π : X.S ⟶ U.S} {ρ : Y.S ⟶ V.S}

/-- Clear the poles by the chosen base twist, following the proof of
Session5.generatedTwist. No compatibility of different open models is
assumed beyond the common system of frames. -/
private theorem common_sections {D : Divisor X} (hd : Generated π D) (M : Divisor X)
    (hcov : ∀ x : X.S, ∃ (V : U.S.affineOpens) (t : X.F),
      π x ∈ V.val ∧ t ≠ 0 ∧
      (∀ P : Prime X, π P.val ∈ V.val → (ord P t : ℝ) + M P = 0) ∧
      ∀ P : Prime X, π P.val ∉ V.val → 1 ≤ (ord P t : ℝ) + M P) :
    ∃ (N : ℕ) (F : Finset X.F), F.Nonempty ∧ 0 ∉ F ∧
      ∀ P : Prime X, IsLeast {z : ℝ | ∃ t ∈ F, z = (D + N • M) P + ord P t} 0 := by
  have hloc (x : X.S) : ∃ (n : ℕ) (s : GlobalFrame (D + n • M)), x ∈ s.nv := by
    obtain ⟨V,t,hv,ht,hz,hp⟩ := hcov x
    obtain ⟨f,hf,hf0,O,ho,he⟩ := hd.2 V x hv
    have hs (P : Prime X) (h : P.val ∈ π ⁻¹ᵁ V.val) : 0 ≤ (ord P f : ℝ)+D P := by
      simpa only [Nat.cast_one,one_mul] using (unroundedSectionTest _ _ _ _ hf0).mp hf P h
    obtain ⟨n,hn⟩ := clear_poles (W := ⊤) D M f t hf0 ht hs hz
      (fun P _ h => zero_lt_one.trans_le (hp P h))
    refine ⟨n,GlobalFrame.ofMem (fun P => hn P trivial) ⟨mul_ne_zero hf0 (pow_ne_zero n ht),
      O ⊓ π ⁻¹ᵁ V.val,⟨ho,hv⟩,fun P h => ?_⟩⟩
    have e := he P h.1
    have e' := hz P h.2
    simp only [Nat.cast_one,one_mul,ord,Scheme.ord_mul hf0 (pow_ne_zero _ ht),Scheme.ord_pow,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Finsupp.add_apply,Finsupp.smul_apply,
      nsmul_eq_mul] at e e' ⊢
    linarith only [e,congrArg (fun v : ℝ => (n : ℝ)*v) e']
  choose n s hs using hloc
  have := X.compact
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => ((s x).nv : Set X.S))
    (fun x => (s x).nv.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hs x⟩)
  let N := I.sup n
  have hspan : Spanned (D + N • M) := by
    intro x
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
    obtain ⟨V,t,hv,ht,hz,hp⟩ := hcov x
    have hnn (P : Prime X) : 0 ≤ (ord P t : ℝ)+M P := by
      by_cases h : π P.val ∈ V.val
      · exact (hz P h).ge
      · exact zero_le_one.trans (hp P h)
    obtain ⟨v,hv'⟩ := GlobalFrame.ofMem hnn (x := x)
      ⟨ht,π ⁻¹ᵁ V.val,hv,fun P h => by simpa only [Nat.cast_one,one_mul] using hz P h⟩
    obtain ⟨w,hw⟩ := v.power (N - n y)
    obtain ⟨u,hu⟩ := (s y).product w
    have hle : n y ≤ N := Finset.le_sup hy
    have he : D + N • M = D + n y • M + (N - n y) • M := by
      rw [add_assoc,← add_smul,Nat.add_sub_of_le hle]
    rw [he]
    exact ⟨u,by rw [hu]; exact ⟨hxy,hw hv'⟩⟩
  choose u hu using hspan
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover (fun x => ((u x).nv : Set X.S))
    (fun x => (u x).nv.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hu x⟩)
  have cover (x : X.S) := Set.mem_iUnion₂.mp (hJ (Set.mem_univ x))
  obtain ⟨x,hx,-⟩ := cover (genericPoint X.S)
  refine ⟨N,J.image (fun x => (u x).f),Finset.image_nonempty.mpr ⟨x,hx⟩,?_,fun P => ?_⟩
  · intro h
    obtain ⟨y,_,e⟩ := Finset.mem_image.mp h
    exact (u y).ne e
  obtain ⟨y,hy,hP⟩ := cover P.val
  refine ⟨⟨_,Finset.mem_image_of_mem _ hy,by rw [add_comm,(u y).eq P hP]⟩,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hf
  rw [add_comm]
  exact (u z).nn P

/-- Rational functions are transported using the open immersion on
the fixed model and both maps of the normal graph. -/
private theorem frame_transport (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hy : IsNormal Y.S)
    (φ : BirationalContraction ρ) :
    ∃ e : X.F ≃+* φ.Y.F, ∀ (E : Prime φ.W) (P : Prime Y) (Q : Prime φ.Y),
      φ.a.f E.val = P.val → φ.b.f E.val = Q.val → ∀ t, ord Q (e t) = ord (prime i P) t := by
  have := dominant i
  refine ⟨(RingEquiv.ofBijective _ (open_bijective i)).trans
    (φ.a.pull.trans φ.b.pull.symm),fun E P Q hp hq t => ?_⟩
  change ord Q (φ.b.pull.symm (φ.a.pull (dominantFunctionFieldMap i t))) = _
  rw [← φ.b.ord_pull φ.normal φ.normalW E Q hq,φ.b.pull.apply_symm_apply,
    φ.a.ord_pull hy φ.normalW E P hp,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  rfl

/-- Generating sections on the small model over an affine open immersion
of bases may be taken on the inverse images of affine opens of the
original base. This works for any affine morphism of bases. -/
private theorem generated_comp (j : V.S ⟶ U.S) [IsAffineHom j]
    {A : Divisor Y} (ha : Generated ρ A) : Generated (ρ ≫ j) A := by
  refine ⟨ha.1,fun O x hx => ?_⟩
  exact ha.2 ⟨j ⁻¹ᵁ O.val,O.property.preimage j⟩ x hx

set_option maxHeartbeats 600000 in
theorem sections_on_open (hX : IsNormal X.S) (hY : IsNormal Y.S)
    (i : Y.S ⟶ X.S) [IsOpenImmersion i] (j : V.S ⟶ U.S) [IsAffineHom j]
    (he : i ≫ π = ρ ≫ j)
    (φ : BirationalContraction ρ) (hs : SmallMap φ)
    {D : Divisor X} {A : Divisor φ.Y}
    (ha : Generated φ.ρ A) (ht : TransformsTo φ (divisor i D) A) :
    ∃ (M : Divisor X) (N : ℕ) (F : Finset X.F), BaseTwist π M ∧ F.Nonempty ∧ 0 ∉ F ∧
      ∀ P : Prime Y, IsLeast {z : ℝ | ∃ t ∈ F,
        z = (D + N • M) (prime i P) + ord (prime i P) t} 0 := by
  obtain ⟨M,hM,hcov⟩ := affineBaseTwist hX π
  obtain ⟨L,hL,-⟩ := transformUnique hY φ (divisor i M)
  obtain ⟨e,he'⟩ := frame_transport i hY φ
  have base (w : φ.W.S) : π (i (φ.a.f w)) = j (φ.ρ (φ.b.f w)) := by
    change (φ.a.f ≫ i ≫ π) w = (φ.b.f ≫ φ.ρ ≫ j) w
    rw [he,← Category.assoc,φ.overBase,Category.assoc]
  have fr (y : φ.Y.S) : ∃ (O : U.S.affineOpens) (u : φ.Y.F),
      (φ.ρ ≫ j) y ∈ O.val ∧ u ≠ 0 ∧
      (∀ Q : Prime φ.Y, (φ.ρ ≫ j) Q.val ∈ O.val → (ord Q u : ℝ) + L Q = 0) ∧
      ∀ Q : Prime φ.Y, (φ.ρ ≫ j) Q.val ∉ O.val → 1 ≤ (ord Q u : ℝ) + L Q := by
    obtain ⟨w,rfl⟩ := Resolution.surjective φ.b y
    obtain ⟨O,t,hO,ht,h0,h1⟩ := hcov (i (φ.a.f w))
    rw [base] at hO
    refine ⟨O,e t,hO,(map_ne_zero_iff e e.injective).mpr ht,?_⟩
    have aux (Q : Prime φ.Y) : ∃ P : Prime Y,
        π (i P.val) = (φ.ρ ≫ j) Q.val ∧ ord Q (e t) = ord (prime i P) t ∧ L Q = M (prime i P) := by
      obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
      let P : Prime Y := ⟨_,φ.noExtraction E (by rw [hE,Q.property])⟩
      exact ⟨P,by rw [← hE]; exact base E.val,he' E P Q rfl hE _,hL E P Q rfl hE⟩
    constructor
    · intro Q hQ
      obtain ⟨P,hp,hu,hv⟩ := aux Q
      rw [hu,hv]
      exact h0 (prime i P) (by rw [← hp] at hQ; exact hQ)
    · intro Q hQ
      obtain ⟨P,hp,hu,hv⟩ := aux Q
      rw [hu,hv]
      exact h1 (prime i P) (by rw [← hp] at hQ; exact hQ)
  obtain ⟨N,G,hG,h0,hmin⟩ := common_sections (generated_comp j ha) L fr
  refine ⟨M,N,G.image e.symm,hM,Finset.image_nonempty.mpr hG,?_,fun P => ?_⟩
  · intro h
    obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp h
    exact h0 ((map_eq_zero_iff e.symm e.symm.injective).mp hz' ▸ hz)
  obtain ⟨E,hE⟩ := (φ.a.primeOver hY P).exists
  let Q : Prime φ.Y := ⟨_,hs E (by rw [hE,P.property])⟩
  have val (g : φ.Y.F) :
      (D + N • M) (prime i P) + ord (prime i P) (e.symm g) =
        (A + N • L) Q + ord Q g := by
    simp only [Finsupp.add_apply,Finsupp.smul_apply,hL E P Q hE rfl,ht E P Q hE rfl,coeff,
      ← he' E P Q hE rfl,e.apply_symm_apply]
  obtain ⟨g,hg,hg'⟩ := (hmin Q).1
  refine ⟨⟨_,Finset.mem_image_of_mem _ hg,hg'.trans (val g).symm⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ht
  rw [val]
  exact (hmin Q).2 ⟨f,hf,rfl⟩

end BCHM.Graphs.SmallModels
end
