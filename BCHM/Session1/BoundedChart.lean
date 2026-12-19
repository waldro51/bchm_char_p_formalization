module

public import BCHM.Types.Bounded
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The product of an embedding and a free system, in rational coordinates. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.ProductChart
variable {k : Type u} [Field k] {X : Variety k}
  {H D : Divisor X} {T : Set X.F}
attribute [local instance] Variety.scalars

def chart (D : Divisor X) (s : X.F) : X.S.Opens :=
  ⟨{x | GeneratesAt D 1 s x},isOpen_iff_forall_mem_open.mpr fun x hx => by
    obtain ⟨hs,V,hV,h⟩ := hx
    exact ⟨V,fun y hy => ⟨hs,V,hy,h⟩,V.isOpen,hV⟩⟩

private theorem ratio (hx : IsNormal X.S) (U : X.S.Opens) [Nonempty U]
    {t s : X.F} (h : U ≤ chart D s) (ht : t ≠ 0) (ht' : t ∈ complete D 1) :
    ∃ a : Γ(X.S,U), X.S.germToFunctionField U a = t/s := by
  apply ExistsUnique.exists
  apply regularInCodimensionOne hx
  intro P hP
  obtain ⟨hs,V,hv,he⟩ := h hP
  have h₀ := he P hv
  have h₁ := (unroundedSectionTest D ⊤ 1 t ht).mp ht' P trivial
  rw [ord,Scheme.ord_div _ ht hs,sub_nonneg]
  change ord P s ≤ ord P t
  exact_mod_cast (show (ord P s : ℝ) ≤ (ord P t : ℝ) by linarith)

private theorem extend {U V : X.S.Opens} [Nonempty U] [Nonempty V]
    (hU : IsAffineOpen U) (t : Γ(X.S,U)) [Nonempty (X.S.basicOpen t)]
    (hv : X.S.basicOpen t ≤ V) (y : Γ(X.S,V)) :
    ∃ (m : ℕ) (b : Γ(X.S,U)), X.S.germToFunctionField V y * (X.S.germToFunctionField U t)^m =
      X.S.germToFunctionField U b := by
  let W := X.S.basicOpen t
  let z := X.S.presheaf.map (homOfLE hv).op y
  have := hU.isLocalization_basicOpen t
  obtain ⟨⟨b,_,m,rfl⟩,hb⟩ := IsLocalization.surj (Submonoid.powers t) z
  have hf (a : Γ(X.S,U)) :
      X.S.germToFunctionField W (algebraMap Γ(X.S,U) Γ(X.S,W) a) = X.S.germToFunctionField U a :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hz : X.S.germToFunctionField W z = X.S.germToFunctionField V y :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have he := congrArg (X.S.germToFunctionField W) hb
  change X.S.germToFunctionField W (z * algebraMap Γ(X.S,U) Γ(X.S,W) (t^m)) =
    X.S.germToFunctionField W (algebraMap Γ(X.S,U) Γ(X.S,W) b) at he
  rw [map_mul,hz,hf,hf,map_pow] at he
  exact ⟨m,b,he⟩

private theorem denominators (hx : IsNormal X.S)
    (ha : ∀ t ∈ T, t ≠ 0 ∧ t ∈ complete D 1)
    (hg : ∀ x : X.S, ∃ t ∈ T, GeneratesAt D 1 t x)
    (U : X.S.Opens) [Nonempty U] (hU : IsAffineOpen U) {s : X.F} (hs : s ∈ T)
    (x : X.S) (hxU : x ∈ U) :
    ∃ (a b : Γ(X.S,U)) (v : X.F), v ∈ T ∧ x ∈ X.S.basicOpen a ∧
      X.S.basicOpen b ≤ U ⊓ chart D s ∧ Nonempty (X.S.basicOpen b) ∧
      X.S.germToFunctionField U a = X.S.germToFunctionField U b * (v/s) := by
  obtain ⟨v,hv,hvx⟩ := hg x
  obtain ⟨t,hD,hxt⟩ := hU.exists_basicOpen_le (V := chart D v) ⟨x,hvx⟩ hxU
  have ht : Nonempty (X.S.basicOpen t) := ⟨⟨x,hxt⟩⟩
  have ht0 : X.S.germToFunctionField U t ≠ 0 := by
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hxU]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen t x hxU).mp hxt).ne_zero
  obtain ⟨hs0,hs'⟩ := ha s hs
  have hv0 := (ha v hv).1
  obtain ⟨r,hr⟩ := ratio hx _ hD hs0 hs'
  obtain ⟨m,b,hb⟩ := extend hU t le_rfl r
  rw [hr] at hb
  have he : X.S.germToFunctionField U (t*b) = (s/v) * X.S.germToFunctionField U (t^(m+1)) := by
    rw [map_mul,← hb,map_pow,pow_succ]
    ring
  have he' : X.S.germToFunctionField U (t*b) ≠ 0 := by
    rw [he,map_pow]
    exact mul_ne_zero (div_ne_zero hs0 hv0) (pow_ne_zero _ ht0)
  refine ⟨t^(m+1),t*b,v,hv,by rwa [Scheme.basicOpen_pow _ _ (Nat.succ_pos m)],?_,?_,?_⟩
  · intro y hy
    refine ⟨X.S.basicOpen_le _ hy,hs0,X.S.basicOpen (t*b),hy,fun P hP => ?_⟩
    have hp' : P.val ∈ X.S.basicOpen t := by rw [Scheme.basicOpen_mul] at hP; exact hP.1
    obtain ⟨_,V,hV,hv'⟩ := hD hp'
    have h₀ := hv' P hV
    have h₁ := Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen _ _
      (X.S.basicOpen_le _ hP)).mp hP)
    have h₂ := Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen _ _
      (X.S.basicOpen_le _ hp')).mp hp')
    rw [X.S.algebraMap_germ_eq_germToFunctionField,he,map_pow,
      Scheme.ord_mul (div_ne_zero hs0 hv0) (pow_ne_zero _ ht0),
      Scheme.ord_div _ hs0 hv0,Scheme.ord_pow] at h₁
    rw [X.S.algebraMap_germ_eq_germToFunctionField] at h₂
    rw [h₂,mul_zero,add_zero,sub_eq_zero] at h₁
    rw [ord,h₁]
    exact h₀
  · by_contra hn
    have h0 := (basicOpen_eq_bot_iff (t*b)).mp (show X.S.basicOpen (t*b) = ⊥ from
      bot_unique fun y hy => (hn ⟨⟨y,hy⟩⟩).elim)
    exact he' (by rw [h0,map_zero])
  · rw [he,mul_right_comm,div_mul_div_cancel₀ hv0,div_self hs0,one_mul]

private theorem idealTop {U : X.S.Opens} (hU : IsAffineOpen U) (I : Ideal Γ(X.S,U))
    (h : ∀ x ∈ U, ∃ a ∈ I, x ∈ X.S.basicOpen a) : I = ⊤ := by
  have hs : Ideal.span (I : Set Γ(X.S,U)) = ⊤ := by
    apply hU.self_le_iSup_basicOpen_iff.mp
    intro x hx
    obtain ⟨a,ha,hx⟩ := h x hx
    exact Opens.mem_iSup.mpr ⟨⟨a,ha⟩,hx⟩
  rwa [Ideal.span_eq] at hs

private theorem affine (hx : IsNormal X.S)
    (ha : ∀ t ∈ T, t ≠ 0 ∧ t ∈ complete D 1)
    (hg : ∀ x : X.S, ∃ t ∈ T, GeneratesAt D 1 t x)
    (U : X.S.Opens) [Nonempty U] (hU : IsAffineOpen U) {s : X.F} (hs : s ∈ T)
    [Nonempty (U ⊓ chart D s : X.S.Opens)] :
    IsAffineOpen (U ⊓ chart D s) := by
  let V := U ⊓ chart D s
  let f := (X.S.presheaf.map (homOfLE (show V ≤ U from inf_le_left)).op).hom
  let J := Ideal.span {b : Γ(X.S,V) | IsAffineOpen (X.S.basicOpen b)}
  refine isAffineOpen_of_isAffineOpen_basicOpen V
    {b : Γ(X.S,V) | IsAffineOpen (X.S.basicOpen b)} ?_ (fun _ h => h)
  have hcomap : J.comap f = ⊤ := by
    apply idealTop hU
    intro x hx'
    obtain ⟨a,b,v,hv,hxa,hb,_,he⟩ := denominators hx ha hg U hU hs x hx'
    refine ⟨a,?_,hxa⟩
    obtain ⟨w,hw⟩ := ratio hx V inf_le_right (ha v hv).1 (ha v hv).2
    have hres (y : Γ(X.S,U)) : X.S.germToFunctionField V (f y) = X.S.germToFunctionField U y :=
      TopCat.Presheaf.germ_res_apply _ _ _ _ _
    have he' : f a = f b * w := X.S.germToFunctionField_injective V
      (by rw [map_mul,hres,hres,hw,he])
    rw [Ideal.mem_comap,he']
    apply J.mul_mem_right
    apply Ideal.subset_span
    change IsAffineOpen (X.S.basicOpen (X.S.presheaf.map (homOfLE (show V ≤ U from inf_le_left)).op b))
    rw [Scheme.basicOpen_res,inf_eq_right.mpr hb]
    exact hU.basicOpen _
  apply (Ideal.eq_top_iff_one J).mpr
  have h : (1 : Γ(X.S,U)) ∈ J.comap f := by rw [hcomap]; trivial
  simpa only [Ideal.mem_comap,map_one] using h

private theorem coordinates (hx : IsNormal X.S)
    (ha : ∀ t ∈ T, t ≠ 0 ∧ t ∈ complete D 1)
    (hg : ∀ x : X.S, ∃ t ∈ T, GeneratesAt D 1 t x)
    (U : X.S.Opens) [Nonempty U] (hU : IsAffineOpen U) {s : X.F} (hs : s ∈ T)
    [Nonempty (U ⊓ chart D s : X.S.Opens)]
    (B : Subalgebra k X.F)
    (hB : ∀ a : Γ(X.S,U), X.S.germToFunctionField U a ∈ B)
    (hT : ∀ t ∈ T, t/s ∈ B)
    (y : Γ(X.S,U ⊓ chart D s)) : X.S.germToFunctionField _ y ∈ B := by
  let V := U ⊓ chart D s
  let z := X.S.germToFunctionField V y
  let g := (X.S.germToFunctionField U).hom
  let I : Ideal Γ(X.S,U) := {
    carrier := {a | z * g a ∈ B}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      change z * g (a+b) ∈ B
      rw [map_add,mul_add]
      exact B.add_mem ha hb
    smul_mem' := by
      intro c a ha
      change z * g (c • a) ∈ B
      rw [smul_eq_mul,map_mul,mul_left_comm]
      exact B.mul_mem (hB c) ha }
  have hi : I = ⊤ := by
    apply idealTop hU
    intro x hx'
    obtain ⟨a,b,v,hv,hxa,hb,hne,he⟩ := denominators hx ha hg U hU hs x hx'
    obtain ⟨m,c,hc⟩ := extend hU b hb y
    refine ⟨a^(m+1),?_,by rwa [Scheme.basicOpen_pow _ _ (Nat.succ_pos m)]⟩
    change z * g (a^(m+1)) ∈ B
    change g a = g b * (v/s) at he
    change z * (g b)^m = g c at hc
    rw [map_pow,pow_succ,he,mul_pow,← mul_assoc,← mul_assoc z _ (_ ^ m),hc]
    exact B.mul_mem (B.mul_mem (hB c) (B.pow_mem (hT _ hv) _)) (B.mul_mem (hB b) (hT _ hv))
  have h1 : (1 : Γ(X.S,U)) ∈ I := by rw [hi]; trivial
  change z * g 1 ∈ B at h1
  rwa [map_one,mul_one] at h1

theorem section_mul {s t : X.F} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : s ∈ complete H 1) (g : t ∈ complete D 1) : s*t ∈ complete (H+D) 1 := by
  apply (unroundedSectionTest _ _ _ _ (mul_ne_zero hs ht)).mpr
  intro P _
  have h₁ := (unroundedSectionTest _ _ _ _ hs).mp h P trivial
  have h₂ := (unroundedSectionTest _ _ _ _ ht).mp g P trivial
  rw [Finsupp.add_apply,ord,Scheme.ord_mul hs ht,Int.cast_add]
  unfold ord at *
  linarith

theorem gen_mul {s t : X.F} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : s ∈ complete H 1) (g : t ∈ complete D 1) (x : X.S) :
    GeneratesAt (H+D) 1 (s*t) x ↔ GeneratesAt H 1 s x ∧ GeneratesAt D 1 t x := by
  have he (P : Prime X) :
      (ord P (s*t) : ℝ) + (↑(1:ℕ) : ℝ) * (H+D) P = 0 ↔
        (ord P s : ℝ) + (↑(1:ℕ) : ℝ) * H P = 0 ∧
        (ord P t : ℝ) + (↑(1:ℕ) : ℝ) * D P = 0 := by
    have h₁ := (unroundedSectionTest _ _ _ _ hs).mp h P trivial
    have h₂ := (unroundedSectionTest _ _ _ _ ht).mp g P trivial
    rw [Finsupp.add_apply,ord,Scheme.ord_mul hs ht,Int.cast_add]
    unfold ord at *
    constructor
    · intro h; constructor <;> linarith
    · rintro ⟨h,h'⟩; linarith
  constructor
  · rintro ⟨_,U,hU,h⟩
    exact ⟨⟨hs,U,hU,fun P hP => ((he P).mp (h P hP)).1⟩,
      ⟨ht,U,hU,fun P hP => ((he P).mp (h P hP)).2⟩⟩
  · rintro ⟨⟨_,U,hU,h⟩,⟨_,V,hV,g⟩⟩
    exact ⟨mul_ne_zero hs ht,U ⊓ V,⟨hU,hV⟩,fun P hP =>
      (he P).mpr ⟨h P hP.1,g P hP.2⟩⟩

private theorem range_includes (hx : IsNormal X.S) (V : X.S.Opens) [Nonempty V]
    (s : X.F) (h : V ≤ chart D s) (S : Set X.F)
    (hs : ∀ t ∈ S, t ≠ 0 ∧ t ∈ complete D 1) :
    (Algebra.adjoin k ((· / s) '' S) : Set X.F) ⊆
      Set.range (fun y : Γ(X.S,V) => X.S.germToFunctionField V y) := by
  intro z hz
  change z ∈ Algebra.adjoin k ((· / s) '' S) at hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨t,ht,rfl⟩ := hz
    exact ratio hx V h (hs t ht).1 (hs t ht).2
  | algebraMap c =>
    let a := X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)
    exact ⟨X.S.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op a,
      TopCat.Presheaf.germ_res_apply _ _ _ _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add (X.S.germToFunctionField V).hom _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a*b,map_mul (X.S.germToFunctionField V).hom _ _⟩

/-- A system containing all products of coordinates of an embedding
with a generating family of sections of a second divisor embeds the sum. -/
theorem product (hx : IsNormal X.S) {n : ℕ} {s : Fin n → X.F} (he : Embedding H s)
    (hc : Cartier (H+D)) (W : Set X.F) (ha : T ⊆ complete D 1)
    (hg : ∀ x : X.S, ∃ t ∈ T, GeneratesAt D 1 t x)
    (hw : ∀ i, ∀ t ∈ T, s i * t ∈ W) : CanEmbed W (H+D) := by
  choose t ht htg using hg
  have := X.compact
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (chart D (t x) : Set X.S)) (fun x => (chart D (t x)).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,htg x⟩)
  let R := Set.range (fun j : I => t j.val)
  have hR (v : X.F) (hv : v ∈ R) : v ≠ 0 ∧ v ∈ complete D 1 := by
    obtain ⟨j,rfl⟩ := hv
    exact ⟨(htg _).1,ha (ht _)⟩
  have gen (x : X.S) : ∃ v ∈ R, GeneratesAt D 1 v x := by
    obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
    exact ⟨_,Set.mem_range_self (⟨j,hj⟩ : I),hx⟩
  let e := Fintype.equivFin (Fin n × I)
  let u := fun i => s (e.symm i).1 * t (e.symm i).2.val
  have hu (i) : u i ≠ 0 ∧ u i ∈ complete (H+D) 1 :=
    ⟨mul_ne_zero (he.2.1 _).1 (htg _).1,
      section_mul (he.2.1 _).1 (htg _).1 (he.2.1 _).2 (ha (ht _))⟩
  have gu (i : Fin n) (j : I) (x : X.S) :
      GeneratesAt (H+D) 1 (u (e (i,j))) x ↔ GeneratesAt H 1 (s i) x ∧
        GeneratesAt D 1 (t j.val) x := by
    simpa only [u,Equiv.symm_apply_apply] using
      gen_mul (he.2.1 i).1 (htg j.val).1 (he.2.1 i).2 (ha (ht j.val)) x
  refine ⟨_,u,⟨hc,hu,fun x => ?_,fun a => ?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := he.2.2.1 x
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := gen x
    exact ⟨_,(gu i j x).mpr ⟨hi,hj⟩⟩
  · obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective a
    obtain ⟨U,hU,hf,hgen,hEq⟩ := he.2.2.2 i
    let V := U ⊓ chart D (t j.val)
    have hn : Nonempty V := by
      obtain ⟨⟨x,hx⟩⟩ := hU
      exact ⟨⟨genericPoint X.S,
        ((genericPoint_spec X.S).specializes (Set.mem_univ x)).mem_open U.isOpen hx,
        ((genericPoint_spec X.S).specializes (Set.mem_univ j.val)).mem_open
          (chart D (t j.val)).isOpen (htg _)⟩⟩
    have hmem (x : X.S) : x ∈ V ↔ GeneratesAt (H+D) 1 (u (e (i,j))) x :=
      (and_congr (hgen x) Iff.rfl).trans (gu i j x).symm
    refine ⟨V,hn,affine hx hR gen U hf (Set.mem_range_self j),hmem,Set.Subset.antisymm ?_ ?_⟩
    · let B := Algebra.adjoin k (Set.range fun b => u b / u (e (i,j)))
      rintro _ ⟨y,rfl⟩
      apply coordinates hx hR gen U hf (Set.mem_range_self j) B _ _ y
      · intro a
        have hr : X.S.germToFunctionField U a ∈ Algebra.adjoin k (Set.range fun l => s l / s i) :=
          (Set.ext_iff.mp hEq _).mp ⟨a,rfl⟩
        apply Algebra.adjoin_le _ hr
        rintro _ ⟨l,rfl⟩
        exact Algebra.subset_adjoin ⟨e (l,j),by simp [u,mul_div_mul_right _ _ (htg j.val).1]⟩
      · rintro _ ⟨l,rfl⟩
        exact Algebra.subset_adjoin ⟨e (i,l),by simp [u,mul_div_mul_left _ _ (he.2.1 i).1]⟩
    · rw [show Set.range (fun l => u l / u (e (i,j))) =
          (· / u (e (i,j))) '' Set.range u by ext; simp]
      apply range_includes hx V _ (fun x hx => (hmem x).mp hx)
      rintro _ ⟨l,rfl⟩
      exact hu l
  · rintro _ ⟨i,rfl⟩
    exact hw _ _ (ht _)

end BCHM.Bounded.ProductChart
