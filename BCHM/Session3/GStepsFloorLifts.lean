module

public import BCHM.Session3.GStepsPower
public import BCHM.Types.Valuations
import Mathlib.Tactic.Ring
public import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Passing from sections of a line bundle on a closed prime to the
local rational lifts used in the Frobenius extension theorem. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.FloorLifts
open BPF Comparison
variable {k : Type u} [Field k] {X U : Variety k} {D : Divisor X} {O : X.S.Opens}
    {T : Scheme.{u}} {ι : T ⟶ X.S} {n m : ℕ} {π : X.S ⟶ U.S}

structure Lift (L : Line X.S) (ι : T ⟶ X.S) (n : ℕ) (O : X.S.Opens) where
  s : ∀ i, Γ(T,(ι ⁻¹ᵁ O) ⊓ (ι ⁻¹ᵁ L.V i))
  glues : ∀ i j y, ∀ hy : ι y ∈ O, ∀ hi : ι y ∈ L.V i, ∀ hj : ι y ∈ L.V j,
    T.presheaf.germ ((ι ⁻¹ᵁ O) ⊓ (ι ⁻¹ᵁ L.V i)) y ⟨hy,hi⟩ (s i) =
      ι.stalkMap y (X.S.presheaf.germ (L.V i ⊓ L.V j) (ι y) ⟨hi,hj⟩ (L.u i j).val)^n *
        T.presheaf.germ ((ι ⁻¹ᵁ O) ⊓ (ι ⁻¹ᵁ L.V j)) y ⟨hy,hj⟩ (s j)

variable {L : Line X.S}

private theorem finite_lifts [IsClosedImmersion ι] (hg : Generates L ι n (ι ⁻¹ᵁ O)) :
    ∃ (r : ℕ) (b : Fin r → Lift L ι n O), ∀ (y : T) (hy : ι y ∈ O) (i : L.I)
      (hi : ι y ∈ L.V i), ∃ j, IsUnit (T.presheaf.germ
        ((ι ⁻¹ᵁ O) ⊓ (ι ⁻¹ᵁ L.V i)) y ⟨hy,hi⟩ ((b j).s i)) := by
  have := X.compact
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace ι
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian ι
  have : IsNoetherian T := ⟨⟩
  let V := ι ⁻¹ᵁ O
  have h (y : V) : ∃ (a : Lift L ι n O) (i : L.I), y.val ∈ T.basicOpen (a.s i) := by
    obtain ⟨s,hc,i,hi,hu⟩ := hg y.val y.property
    exact ⟨⟨s,hc⟩,i,(T.mem_basicOpen _ y.val hi).mpr hu⟩
  choose a j ha using h
  obtain ⟨F,hF⟩ := (NoetherianSpace.isCompact (V : Set T)).elim_finite_subcover
    (fun y => (T.basicOpen ((a y).s (j y)) : Set T)) (fun y => (T.basicOpen _).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,ha _⟩)
  let e : Fin F.card ≃ F := (Finset.equivFin F).symm
  refine ⟨_,fun t => a (e t),fun y hy i hi => ?_⟩
  obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp (hF hy)
  obtain ⟨t,ht⟩ := e.surjective ⟨x,hx⟩
  refine ⟨t,?_⟩
  dsimp only
  rw [ht]
  have hj := T.basicOpen_le ((a x).s (j x)) hxy
  have hu := (T.mem_basicOpen _ y hj).mp hxy
  rw [(a x).glues i (j x) y hy hi hj.2]
  exact (((((L.u i (j x)).isUnit.map
    (X.S.presheaf.germ (L.V i ⊓ L.V (j x)) (ι y) ⟨hi,hj.2⟩).hom).map
    (ι.stalkMap y).hom).pow n)).mul hu

structure Window (L : Line X.S) (O : X.S.Opens) where
  i : L.I
  V : X.S.Opens
  nonempty : Nonempty V
  affine : IsAffineOpen V
  le : V ≤ O ⊓ L.V i

theorem Window.cover (L : Line X.S) (x : X.S) (hx : x ∈ O) :
    ∃ W : Window L O, x ∈ W.V := by
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup L.V from L.cover.symm ▸ Opens.mem_top _)
  obtain ⟨V,hV,hy,hle⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ O ⊓ L.V i from ⟨hx,hi⟩)
  exact ⟨⟨i,V,⟨⟨x,hy⟩⟩,hV,hle⟩,hy⟩

private theorem local_lift [IsClosedImmersion ι] (W : Window L O) (b : Lift L ι n O)
    (a : X.F) (ha : EquationOn (m • D) (L.V W.i) a) :
    ∃ f : X.F, IsSection D W.V (n*m) f ∧
      (∀ (x : X.S), x ∈ W.V → ∃ t : X.S.presheaf.stalk x,
        germ X x t = f * a^n ∧ (IsUnit t → GeneratesAt D (n*m) f x)) ∧
      ∀ y : T, ∀ hy : ι y ∈ W.V, ∃ t : X.S.presheaf.stalk (ι y),
        germ X (ι y) t = f * a^n ∧ ι.stalkMap y t =
          T.presheaf.germ _ y (W.le hy) (b.s W.i) := by
  have := W.nonempty
  let h : ι ⁻¹ᵁ W.V ≤ (ι ⁻¹ᵁ O) ⊓ (ι ⁻¹ᵁ L.V W.i) := fun y hy => W.le hy
  obtain ⟨s,hs⟩ := ι.app_surjective W.V W.affine (T.presheaf.map (homOfLE h).op (b.s W.i))
  let f := X.S.germToFunctionField W.V s / a^n
  have he : f*a^n = X.S.germToFunctionField W.V s := div_mul_cancel₀ _ (pow_ne_zero _ ha.1)
  have he' (x : X.S) (hx : x ∈ W.V) : germ X x (X.S.presheaf.germ W.V x hx s) = f * a^n :=
    (X.S.algebraMap_germ_eq_germToFunctionField hx _).trans he.symm
  have eq (P : Prime X) (hp : P.val ∈ W.V) (hf : f ≠ 0) :
      (ord P f : ℝ) + ((n*m:ℕ):ℝ) * D P =
        (ord P (germ X P.val (X.S.presheaf.germ W.V P.val hp s)) : ℝ) := by
    rw [he',ord,ord,Scheme.ord_mul hf (pow_ne_zero _ ha.1),Scheme.ord_pow,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_assoc]
    have hP := ha.2 P (W.le hp).2
    rw [Finsupp.smul_apply,nsmul_eq_mul] at hP
    rw [hP]
    rfl
  refine ⟨f,?_,fun x hx => ⟨_,he' x hx,?_⟩,fun y hy => ⟨_,he' _ hy,?_⟩⟩
  · by_cases hf : f = 0
    · exact Or.inl hf
    apply (unroundedSectionTest _ _ _ _ hf).mpr
    intro P hp
    rw [eq _ hp hf]
    have hn : X.S.presheaf.germ W.V P.val hp s ≠ 0 := by
      intro hz
      have e := he' _ hp
      rw [hz,map_zero] at e
      exact mul_ne_zero hf (pow_ne_zero _ ha.1) e.symm
    exact_mod_cast Scheme.ord_algebraMap_nonneg hn
  · intro ht
    have hf : f ≠ 0 := by
      intro hz
      exact Scheme.algebraMap_functionField_ne_zero ht.ne_zero (by rw [he' _ hx,hz,zero_mul])
    refine ⟨hf,X.S.basicOpen s,(X.S.mem_basicOpen _ _ hx).mpr ht,fun P hp => ?_⟩
    rw [eq P (X.S.basicOpen_le s hp) hf,ord,germ,Scheme.ord_algebraMap_eq_zero_of_isUnit
      ((X.S.mem_basicOpen _ P.val (X.S.basicOpen_le s hp)).mp hp),Int.cast_zero]
  · rw [Scheme.Hom.germ_stalkMap_apply,hs]
    exact T.presheaf.germ_res_apply (homOfLE h) y hy (b.s W.i)

private theorem germ_positive (hx : IsNormal X.S) (P : Prime X)
    (t : X.S.presheaf.stalk P.val) (h0 : germ X P.val t ≠ 0) (hu : ¬ IsUnit t) :
    0 < ord P (germ X P.val t) := by
  have := primeStalkDVR hx P
  have ht : t ≠ 0 := fun he => h0 (by rw [he,map_zero])
  exact (Scheme.mem_maximalIdeal_iff_one_le_ord ht).mp hu

private theorem vanish_overlap (hx : IsNormal X.S) (b : Lift L ι n O)
    (a : L.I → X.F) (ha : ∀ i, EquationOn (m • D) (L.V i) (a i))
    (tr : ∀ i j, ∀ [Nonempty ((L.V i ⊓ L.V j) : X.S.Opens)],
      X.S.germToFunctionField _ (L.u i j).val = a i / a j)
    (W W' : Window L O) (y : T) (hy : ι y ∈ W.V) (hy' : ι y ∈ W'.V)
    (hP : Order.coheight (ι y) = 1) (x : X.S) (hsp : ι y ⤳ x)
    {f g : X.F} (z z' : X.S.presheaf.stalk (ι y))
    (hz : germ X (ι y) z = f*a W.i^n) (hz' : germ X (ι y) z' = g*a W'.i^n)
    (he : ι.stalkMap y z = T.presheaf.germ _ y (W.le hy) (b.s W.i))
    (he' : ι.stalkMap y z' = T.presheaf.germ _ y (W'.le hy') (b.s W'.i)) :
    Vanishes ((n*m) • D) x (f-g) := by
  by_cases h0 : f - g = 0
  · exact .inl h0
  let P : Prime X := ⟨ι y,hP⟩
  have hi := (W.le hy).2
  have hj := (W'.le hy').2
  have : Nonempty (L.V W.i ⊓ L.V W'.i : X.S.Opens) := ⟨⟨_,hi,hj⟩⟩
  let u := X.S.presheaf.germ (L.V W.i ⊓ L.V W'.i) (ι y) ⟨hi,hj⟩ (L.u W.i W'.i).val
  have hu : germ X (ι y) u = a W.i / a W'.i :=
    (X.S.algebraMap_germ_eq_germToFunctionField (U := L.V W.i ⊓ L.V W'.i)
      (x := ι y) ⟨hi,hj⟩ _).trans (tr _ _)
  let t := z - u^n * z'
  have ht : germ X (ι y) t = (f-g)*a W.i^n := by
    dsimp only [t]
    rw [map_sub,map_mul,map_pow,hz,hz',hu,div_pow]
    field_simp [(ha W'.i).1]
    <;> ring
  have hn : ¬ IsUnit t := by
    intro hh
    have ht' : ι.stalkMap y t = 0 := by
      unfold t
      rw [map_sub,map_mul,map_pow,he,he',sub_eq_zero]
      exact b.glues W.i W'.i y (W.le hy).1 hi hj
    exact (hh.map (ι.stalkMap y).hom).ne_zero ht'
  have ht0 : germ X (ι y) t ≠ 0 := ht.symm ▸ mul_ne_zero h0 (pow_ne_zero _ (ha W.i).1)
  have hpos := germ_positive hx P t ht0 hn
  change 0 < ord P (germ X (ι y) t) at hpos
  rw [ht,ord,Scheme.ord_mul h0 (pow_ne_zero _ (ha W.i).1),Scheme.ord_pow] at hpos
  refine Or.inr ⟨P,hsp,?_⟩
  rw [mul_smul,Finsupp.smul_apply,nsmul_eq_mul,(ha W.i).2 P hi]
  exact_mod_cast hpos

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem on_prime (hx : IsNormal X.S) (S : Prime X) (h : SemiOn π D S.locus)
    (A : U.S.affineOpens) : GeneratedOn D (S.locus ∩ (π ⁻¹' (A.val : Set U.S))) := by
  obtain ⟨m,L,T,ι,hm,⟨a,ha,htr⟩,hi,_,hs,n,hn,hg⟩ := h
  let O := π ⁻¹ᵁ A.val
  obtain ⟨r,b,hb⟩ := finite_lifts (O := O) (hg A)
  choose f hf hz hι using fun (W : Window L O) (j : Fin r) =>
    local_lift W (b j) (a W.i) (ha W.i)
  have hc : Cartier (m • D) := by
    intro x
    obtain ⟨W,hx⟩ := Window.cover L (O := ⊤) x trivial
    exact ⟨L.V W.i,a W.i,(W.le hx).2,ha W.i⟩
  refine ⟨n*m,Window L O,Window.V,r,f,mul_pos hn hm,by
    rw [mul_smul]; exact cartierNat hc n,fun x hx => Window.cover L _ hx.2,hf,?_,?_⟩
  · intro W x hx hW
    obtain ⟨y,rfl⟩ := (hs.symm ▸ hx.1 : x ∈ Set.range ι)
    obtain ⟨j,hj⟩ := hb y hx.2 W.i (W.le hW).2
    obtain ⟨t,ht,hgen⟩ := hz W j _ hW
    obtain ⟨u,hu,he⟩ := hι W j y hW
    have hu' : t = u := IsFractionRing.injective _ X.S.functionField (ht.trans hu.symm)
    refine ⟨j,hgen (?_ : IsUnit t)⟩
    rw [hu']
    apply (isUnit_map_iff (ι.stalkMap y).hom _).mp
    exact he.symm ▸ hj
  · intro W W' j x hx' hW hW'
    obtain ⟨y,hy⟩ : S.val ∈ Set.range ι := hs.symm ▸ (subset_closure (Set.mem_singleton S.val) :
      S.val ∈ S.locus)
    have hsp : ι y ⤳ x := hy.symm ▸ specializes_iff_mem_closure.mpr hx'.1
    have h1 := hsp.mem_open W.V.isOpen hW
    have h2 := hsp.mem_open W'.V.isOpen hW'
    obtain ⟨z,hz,he⟩ := hι W j y h1
    obtain ⟨z',hz',he'⟩ := hι W' j y h2
    exact vanish_overlap hx (b j) a ha htr W W' y h1 h2
      (by rw [hy]; exact S.property) x hsp z z' hz hz' he he'

end BCHM.Graphs.FloorLifts
end
