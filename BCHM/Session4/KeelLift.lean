module

public import BCHM.Session4.Generation
public import BCHM.Types.Comparison
public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X : Variety k} {T : Scheme.{u}} {j : T ⟶ X.S}
    {L : Line X.S} {D : Divisor X} {m n : ℕ}

private theorem finiteGenerators [CompactSpace T] (h : Generates L j n ⊤) :
    ∃ (r : ℕ) (s : Fin r → ∀ i, Γ(T,⊤ ⊓ j ⁻¹ᵁ L.V i)),
      (∀ b i l y, ∀ hi : j y ∈ L.V i, ∀ hl : j y ∈ L.V l,
        T.presheaf.germ (⊤ ⊓ j ⁻¹ᵁ L.V i) y ⟨trivial,hi⟩ (s b i) =
          j.stalkMap y (X.S.presheaf.germ (L.V i ⊓ L.V l) (j y) ⟨hi,hl⟩ (L.u i l).val)^n *
            T.presheaf.germ (⊤ ⊓ j ⁻¹ᵁ L.V l) y ⟨trivial,hl⟩ (s b l)) ∧
      ∀ y : T, ∀ i, ∀ hi : j y ∈ L.V i, ∃ b, IsUnit
        (T.presheaf.germ (⊤ ⊓ j ⁻¹ᵁ L.V i) y ⟨trivial,hi⟩ (s b i)) := by
  choose s hs l hl hu using fun y => h y trivial
  let U (y : T) := T.basicOpen (s y (l y))
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun y => (U y : Set T))
    (fun y => (U y).isOpen) (fun y _ => Set.mem_iUnion.mpr
      ⟨y,(T.mem_basicOpen _ y (hl y)).mpr (hu y)⟩)
  let e := (Fintype.equivFin I).symm
  refine ⟨_,fun b => s (e b).val,fun b i l y => hs _ i l y trivial,fun y i hi => ?_⟩
  obtain ⟨z,hz,hy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ y))
  have hzy : y ∈ ⊤ ⊓ j ⁻¹ᵁ L.V (l z) := T.basicOpen_le _ hy
  have hunit := (T.mem_basicOpen _ _ hzy).mp hy
  obtain ⟨b,hb⟩ := e.surjective ⟨z,hz⟩
  refine ⟨b,?_⟩
  dsimp only
  rw [hb]
  change IsUnit (T.presheaf.germ (⊤ ⊓ j ⁻¹ᵁ L.V i) y _ (s z i))
  erw [hs z i (l z) y trivial hi hzy.2]
  exact (((L.u i (l z)).isUnit.map
    (X.S.presheaf.germ (L.V i ⊓ L.V (l z)) (j y) ⟨hi,hzy.2⟩).hom).map (j.stalkMap y).hom |>.pow n).mul hunit

private theorem sectionInFrame (t : X.F) (A : X.S.Opens) [Nonempty A]
    (ht : EquationOn (m • D) A t) (z : Γ(X.S,A)) (n : ℕ) :
    let f := X.S.germToFunctionField A z / t^n
    IsSection D A (n*m) f ∧ ∀ x ∈ X.S.basicOpen z, GeneratesAt D (n*m) f x := by
  let f := X.S.germToFunctionField A z / t^n
  have he : f * t^n = X.S.germToFunctionField A z :=
    div_mul_cancel₀ _ (pow_ne_zero n ht.1)
  have eq (P : Prime X) (hp : P.val ∈ A) (hf : f ≠ 0) :
      (ord P f : ℝ) + ((n*m : ℕ) : ℝ) * D P =
        (ord P (X.S.germToFunctionField A z) : ℝ) := by
    have ht' := ht.2 P hp
    rw [Finsupp.smul_apply,nsmul_eq_mul] at ht'
    rw [Nat.cast_mul,mul_assoc,ht',← he,ord,ord,ord,Scheme.ord_mul hf (pow_ne_zero n ht.1),
      Scheme.ord_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  refine ⟨?_,fun x hx => ?_⟩
  · by_cases hf : f = 0
    · exact Or.inl hf
    apply (unroundedSectionTest _ _ _ _ hf).mpr
    intro P hp
    rw [eq P hp hf,← X.S.algebraMap_germ_eq_germToFunctionField hp]
    have hz : X.S.presheaf.germ A P.val hp z ≠ 0 := by
      intro hz
      apply mul_ne_zero hf (pow_ne_zero n ht.1)
      rw [he,← X.S.algebraMap_germ_eq_germToFunctionField hp,hz,map_zero]
    exact_mod_cast Scheme.ord_algebraMap_nonneg hz
  · have hA := X.S.basicOpen_le z hx
    have hu := (X.S.mem_basicOpen _ _ hA).mp hx
    have hf : f ≠ 0 := by
      apply div_ne_zero _ (pow_ne_zero n ht.1)
      rw [← X.S.algebraMap_germ_eq_germToFunctionField hA]
      exact Scheme.algebraMap_functionField_ne_zero hu.ne_zero
    refine ⟨hf,X.S.basicOpen z,hx,fun P hp => ?_⟩
    rw [eq P (X.S.basicOpen_le z hp) hf,ord]
    exact_mod_cast Scheme.ord_eq_zero_of_mem_basicOpen (⟨P.val,X.S.basicOpen_le z hp⟩ : A) hp

/- A local lift of a frame on a closed subscheme is represented by a
rational section in the original Cartier frame. -/
set_option backward.isDefEq.respectTransparency false in
theorem liftFrameSection (j : T ⟶ X.S) [IsClosedImmersion j] (i : L.I)
    {A : X.S.affineOpens} [Nonempty A.1] (ha : A.1 ≤ L.V i)
    (t : X.F) (ht : EquationOn (m • D) (L.V i) t) (n : ℕ)
    (s : Γ(T,⊤ ⊓ j ⁻¹ᵁ L.V i)) :
    ∃ f : X.F, IsSection D A.1 (n*m) f ∧
      ∀ y : T, ∀ hy : j y ∈ A.1, ∃ z : X.S.presheaf.stalk (j y),
        algebraMap _ X.S.functionField z = f * t^n ∧
        j.stalkMap y z = T.presheaf.germ (⊤ ⊓ j ⁻¹ᵁ L.V i) y ⟨trivial,ha hy⟩ s ∧
        (IsUnit z → GeneratesAt D (n*m) f (j y)) := by
  let u : j ⁻¹ᵁ A.1 ⟶ ⊤ ⊓ j ⁻¹ᵁ L.V i := homOfLE fun _ h => ⟨trivial,ha h⟩
  obtain ⟨a,he⟩ := j.app_surjective _ A.2 (T.presheaf.map u.op s)
  obtain ⟨hs,hg⟩ := sectionInFrame t A.1 (D := D) (m := m)
    ⟨ht.1,fun P h => ht.2 P (ha h)⟩ a n
  refine ⟨_,hs,fun y hy => ⟨X.S.presheaf.germ _ _ hy a,?_,?_,
      fun hu => hg _ ((X.S.mem_basicOpen _ _ hy).mpr hu)⟩⟩
  · rw [X.S.algebraMap_germ_eq_germToFunctionField,div_mul_cancel₀ _ (pow_ne_zero n ht.1)]
  · erw [Scheme.Hom.germ_stalkMap_apply,he,TopCat.Presheaf.germ_res_apply]

private theorem vanishesOfKernel (hx : IsNormal X.S) (y : T) (P : Prime X)
    (hy : j y = P.val) (x : X.S) (hsp : P.val ⤳ x) (f t : X.F)
    (ht : t ≠ 0) (he : (m • D) P = (ord P t : ℝ))
    (z : X.S.presheaf.stalk (j y)) (hz : j.stalkMap y z = 0)
    (ha : algebraMap _ X.S.functionField z = f * t^n) :
    Comparison.Vanishes ((n*m) • D) x f := by
  by_cases hf : f = 0
  · exact Or.inl hf
  let R : Prime X := ⟨j y,hy.symm ▸ P.property⟩
  have her : (m • D) R = (ord R t : ℝ) := by
    rw [show R = P from Subtype.ext hy]
    exact he
  have := primeStalkDVR hx R
  have hnz : z ≠ 0 := by
    intro h
    rw [h,map_zero] at ha
    exact mul_ne_zero hf (pow_ne_zero n ht) ha.symm
  have hm : z ∈ IsLocalRing.maximalIdeal (X.S.presheaf.stalk (j y)) :=
    fun hu => (hu.map (j.stalkMap y).hom).ne_zero hz
  have hpos : 0 < ord R (f*t^n) := by
    rw [← ha]
    exact zero_lt_one.trans_le ((Scheme.mem_maximalIdeal_iff_one_le_ord hnz).mp hm)
  refine Or.inr ⟨R,show j y ⤳ x from hy.symm ▸ hsp,?_⟩
  have hreal : 0 < (ord R (f*t^n) : ℝ) := by exact_mod_cast hpos
  rw [mul_smul,Finsupp.smul_apply,nsmul_eq_mul,her]
  simpa only [ord,Scheme.ord_mul hf (pow_ne_zero n ht),Scheme.ord_pow,Int.cast_add,
    Int.cast_mul,Int.cast_natCast] using hreal

/- A finite family generating a power on the closed subscheme gives
compatible local rational representatives along the support of the divisor. -/
set_option backward.isDefEq.respectTransparency false in
theorem generatedOnOfLine (hx : IsNormal X.S) {E : Divisor X} [IsClosedImmersion j]
    (hrange : Set.range j = support E) (hm : 0 < m) (hL : Presents L (m • D))
    (hn : 0 < n) (hg : Generates L j n ⊤) : Comparison.GeneratedOn D (support E) := by
  have := X.compact
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace j
  obtain ⟨r,s,hs,hu⟩ := finiteGenerators hg
  obtain ⟨t,ht,htr⟩ := hL
  let I := {a : L.I × X.S.affineOpens // Nonempty a.2.val ∧ a.2.val ≤ L.V a.1}
  let V : I → X.S.Opens := fun i => i.1.2.val
  let c : I → L.I := fun i => i.1.1
  have hV (i : I) : V i ≤ L.V (c i) := i.2.2
  have lifts := fun (i : I) (b : Fin r) =>
    letI : Nonempty i.1.2.val := i.2.1
    liftFrameSection j (L := L) (c i) (A := i.1.2) (hV i)
      (t (c i)) (ht (c i)) n (s b (c i))
  choose f hf hz using lifts
  have hcover (x : X.S) : ∃ i, x ∈ L.V i := Opens.mem_iSup.mp
    (show x ∈ iSup L.V from L.cover.symm ▸ (Opens.mem_top x))
  refine ⟨n*m,I,V,r,f,Nat.mul_pos hn hm,?_,?_,hf,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := hcover x
    refine ⟨L.V i,(t i)^n,hi,pow_ne_zero _ (ht i).1,fun P hp => ?_⟩
    rw [mul_smul,Finsupp.smul_apply,nsmul_eq_mul,(ht i).2 P hp]
    simp [ord,Scheme.ord_pow]
  · intro x _
    obtain ⟨i,hi⟩ := hcover x
    obtain ⟨_,⟨A,ha,rfl⟩,hxA,hle⟩ :=
      X.S.isBasis_affineOpens.exists_subset_of_mem_open hi (L.V i).isOpen
    exact ⟨⟨⟨i,⟨A,ha⟩⟩,⟨⟨x,hxA⟩⟩,hle⟩,hxA⟩
  · intro i x hx' hi
    rw [← hrange] at hx'
    obtain ⟨y,rfl⟩ := hx'
    obtain ⟨b,hb⟩ := hu y (c i) (hV i hi)
    obtain ⟨z,_,he,hg⟩ := hz i b y hi
    exact ⟨b,hg ((isUnit_map_iff (j.stalkMap y).hom z).mp (he.symm ▸ hb))⟩
  · intro i l b x hx' hi hl
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hx'
    have hsp : P.val ⤳ x := specializes_iff_mem_closure.mpr hxP
    have hp : P.val ∈ Set.range j := hrange.symm ▸
      (show P.val ∈ support E from Set.mem_iUnion₂.mpr ⟨P,hP,subset_closure (Set.mem_singleton _)⟩)
    obtain ⟨y,hy⟩ := hp
    have hpi := hsp.mem_open (V i).isOpen hi
    have hpl := hsp.mem_open (V l).isOpen hl
    have hyi : j y ∈ V i := hy.symm ▸ hpi
    have hyl : j y ∈ V l := hy.symm ▸ hpl
    obtain ⟨z,he,hz',_⟩ := hz i b y hyi
    obtain ⟨w,he',hw,_⟩ := hz l b y hyl
    let A := L.V (c i) ⊓ L.V (c l)
    have hyA : j y ∈ A := ⟨hV i hyi,hV l hyl⟩
    have : Nonempty A := ⟨⟨j y,hyA⟩⟩
    let u := X.S.presheaf.germ A (j y) hyA (L.u (c i) (c l)).val
    refine vanishesOfKernel (j := j) (m := m) (n := n) hx y P hy x hsp _
      (t (c i)) (ht _).1 ((ht _).2 P (hV i hpi)) (z-u^n*w) ?_ ?_
    · rw [map_sub,map_mul,map_pow,hz',hw,sub_eq_zero]
      exact hs b (c i) (c l) y hyA.1 hyA.2
    · have hu' : algebraMap _ X.S.functionField u = t (c i) / t (c l) := by
        unfold u
        rw [X.S.algebraMap_germ_eq_germToFunctionField]
        exact htr _ _
      rw [map_sub,map_mul,map_pow,he,he',hu',div_pow]
      have htl := (ht (c l)).1
      field_simp
      <;> ring

end BCHM.BPF
end
end
