module

public import BCHM.Session1.SystemsIncidenceWeil
import BCHM.Session1.SystemsMeeting
import BCHM.Session3.SpreadGeometry
import BCHM.Session1.ChartClearing
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.FrameRelations
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Tactic.Linarith

/-! Relative equivalence and relative positivity on the affine line. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
open Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
    {D E : Divisor X} {m : ℕ} {s : X.F} {V : X.S.Opens}

theorem line_comm (π : X.S ⟶ U.S) : proj X ≫ π = lineMap π ≫ proj U :=
  (linePullback π).w

theorem qRel_proj [IsNormal (line X).S] (hx : IsNormal X.S) (hπ : Contraction (lineMap π))
    (h : QRel π D E) : QRel (lineMap π) (pullLinear D) (pullLinear E) := by
  obtain ⟨m,hm,_,ι,W,t,hw,ht,_⟩ := h
  refine ⟨m,hm,?_⟩
  rw [← map_sub,← map_nsmul]
  apply Meeting.twistOfLocal hπ inferInstance
  intro z
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show proj U z ∈ iSup W by rw [hw]; trivial)
  refine ⟨proj U ⁻¹ᵁ W i,dominantFunctionFieldMap (proj X) (t i),hi,?_⟩
  rw [← Scheme.Hom.comp_preimage,← line_comm,Scheme.Hom.comp_preimage]
  exact equation_proj hx (ht i)

/-- Use a local frame to detect when the pulled-back section generates. -/
theorem framed_section {a : X.F} {x : X.S} (hx : IsNormal X.S) (hv : x ∈ V)
    (hs : s ≠ 0) (h : IsSection D V m s) (ha : LocalEquation D x a) :
    ∃ v : X.S.presheaf.stalk x, algebraMap _ X.S.functionField v = s*a^m ∧
      (IsUnit v ↔ GeneratesAt D m s x) := by
  obtain ⟨A,hA,ha,he⟩ := ha
  let W := V ⊓ A
  have hxW : x ∈ W := ⟨hv,hA⟩
  have : Nonempty W := ⟨⟨x,hxW⟩⟩
  have eqn (P : Prime X) (hP : P.val ∈ W) :
      (ord P s : ℝ) + (↑m : ℝ)*D P = (ord P (s*a^m) : ℝ) := by
    rw [he P hP.2,ord,ord,ord,Scheme.ord_mul hs (pow_ne_zero _ ha),
      Scheme.ord_pow,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  obtain ⟨z,hz,_⟩ := regularInCodimensionOne hx W (s*a^m) (fun P hP => by
    have hh := (unroundedSectionTest D V _ _ hs).mp h P hP.1
    rw [eqn P hP] at hh
    exact_mod_cast hh)
  have hh := (X.S.algebraMap_germ_eq_germToFunctionField hxW z).trans hz
  refine ⟨_,hh,?_,?_⟩
  · intro hu
    refine ⟨hs,X.S.basicOpen z,(X.S.mem_basicOpen z x hxW).mpr hu,fun P hP => ?_⟩
    have hw := X.S.basicOpen_le z hP
    rw [eqn P hw,← hz,ord]
    exact_mod_cast Scheme.ord_eq_zero_of_mem_basicOpen (⟨P.val,hw⟩ : W) hP
  · rintro ⟨_,B,hb,hg⟩
    obtain ⟨v,hu,h'⟩ := germ_unit_of_order_zero hx (V := W ⊓ B) ⟨hxW,hb⟩ _
      (mul_ne_zero hs (pow_ne_zero _ ha)) (fun P hP => by
        have ht := hg P hP.2
        rw [eqn P hP.1] at ht
        exact_mod_cast ht)
    rwa [FaithfulSMul.algebraMap_injective _ _ (hh.trans h'.symm)]

theorem section_proj [IsNormal (line X).S] (hx : IsNormal X.S)
    (hs : s ≠ 0) (h : IsSection D V m s) :
    IsSection (pullLinear D) (proj X ⁻¹ᵁ V) m (dominantFunctionFieldMap (proj X) s) := by
  refine (unroundedSectionTest _ _ _ _ ((map_ne_zero _).mpr hs)).mpr fun P hp => ?_
  change 0 ≤ _ + _ * pull D P
  rcases primeOrGeneric P with hc|hc
  · let Q : Prime X := ⟨_,hc⟩
    have he : proj X P.val = Q.val := rfl
    rw [pull_prime _ he,order_prime hx he]
    exact (unroundedSectionTest _ _ _ _ hs).mp h Q hp
  rw [pull_generic _ hc,order_generic hx hc]
  simp

theorem generates_proj [IsNormal (line X).S] {x : (line X).S} (hx : IsNormal X.S)
    (hd : Cartier D) (hv : proj X x ∈ V) (hs : s ≠ 0) (h : IsSection D V m s) :
    GeneratesAt (pullLinear D) m (dominantFunctionFieldMap (proj X) s) x ↔
      GeneratesAt D m s (proj X x) := by
  obtain ⟨W,t,hw,ht⟩ := hd (proj X x)
  obtain ⟨u,hu,eu⟩ := framed_section (a := t) hx hv hs h ⟨W,hw,ht⟩
  obtain ⟨v,hv',ev⟩ := framed_section (x := x) (a := dominantFunctionFieldMap (proj X) t)
    inferInstance hv ((map_ne_zero _).mpr hs) (section_proj hx hs h)
    ⟨proj X ⁻¹ᵁ W,hw,equation_proj hx ht⟩
  have he : (proj X).stalkMap x u = v := by
    apply FaithfulSMul.algebraMap_injective _ (line X).S.functionField
    rw [← Graphs.dominant_stalk,hu,map_mul,map_pow,hv']
  rw [← eu,← ev,← he]
  exact isUnit_map_iff ((proj X).stalkMap x).hom _


private theorem basic_of_all_order_zero (hx : IsNormal X.S) {A L : X.S.Opens} (q : Γ(X.S,A))
    {x y : X.S} (hqx : x ∈ X.S.basicOpen q) (hy : y ∈ L) (ha : y ∈ A)
    (h : ∀ P : Prime X, P.val ∈ L → P.val ∈ X.S.basicOpen q) :
    y ∈ X.S.basicOpen q := by
  have : Nonempty A := ⟨⟨y,ha⟩⟩
  let t := X.S.germToFunctionField A q
  have ht : t ≠ 0 := by
    have hxA := X.S.basicOpen_le q hqx
    unfold t
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hxA]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen q x hxA).mp hqx).ne_zero
  have he (P : Prime X) (hp : P.val ∈ L) : ord P t = 0 := by
    have h' := X.S.basicOpen_le q (h P hp)
    unfold t
    rw [ord,← X.S.algebraMap_germ_eq_germToFunctionField h']
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen q P.val h').mp (h P hp))
  obtain ⟨u,hu,hut⟩ := germ_unit_of_order_zero hx hy t ht he
  have eq : X.S.presheaf.germ A y ha q = u :=
    FaithfulSMul.algebraMap_injective _ X.S.functionField
      ((X.S.algebraMap_germ_eq_germToFunctionField ha q).trans hut.symm)
  exact (X.S.mem_basicOpen q y ha).mpr (eq.symm ▸ hu)

private theorem strict_extend (hx : IsNormal X.S)
    {A : X.S.Opens} (q : Γ(X.S,A)) {x : X.S} (hxq : x ∈ X.S.basicOpen q)
    (hs : s ≠ 0) (h : IsSection D (X.S.basicOpen q) m s) :
    ∃ t : X.F, IsSection D A m t ∧
      ∀ y ∈ A, GeneratesAt D m t y ↔ y ∈ X.S.basicOpen q ∧ GeneratesAt D m s y := by
  obtain ⟨g,hg,hz,hp⟩ := basic_boundary hx q x hxq
  obtain ⟨r,hr⟩ := clear_poles (V := X.S.basicOpen q) (W := A) (m • D) 0 s g hs hg
    (fun P hP => by
      rw [Finsupp.smul_apply,nsmul_eq_mul]
      exact (unroundedSectionTest _ _ _ _ hs).mp h P hP)
    (fun P hP => by simp [hz P hP])
    (fun P hP hn => by simpa using hp P hP hn)
  simp only [smul_zero,add_zero,Finsupp.smul_apply,nsmul_eq_mul] at hr
  let t := s * g^r * g
  have hu := mul_ne_zero hs (pow_ne_zero r hg)
  have ht : t ≠ 0 := mul_ne_zero hu hg
  have he (P : Prime X) (hP : P.val ∈ X.S.basicOpen q) : ord P t = ord P s := by
    have h₀ : Scheme.ord g P.val = 0 := hz P hP
    simp only [t,ord,Scheme.ord_mul hu hg,Scheme.ord_mul hs (pow_ne_zero r hg),
      Scheme.ord_pow,h₀,mul_zero,add_zero]
  have hp' (P : Prime X) (hP : P.val ∈ A) (hn : P.val ∉ X.S.basicOpen q) :
      0 < (ord P t : ℝ) + m * D P := by
    have hg' : (0:ℝ) < ord P g := by exact_mod_cast hp P hP hn
    rw [show ord P t = ord P (s*g^r) + ord P g from Scheme.ord_mul hu hg,Int.cast_add]
    linarith [hr P hP]
  refine ⟨t,(unroundedSectionTest _ _ _ _ ht).mpr (fun P hP => ?_),fun y hy => ⟨?_,?_⟩⟩
  · by_cases hq : P.val ∈ X.S.basicOpen q
    · rw [he P hq]
      exact (unroundedSectionTest _ _ _ _ hs).mp h P hq
    exact (hp' P hP hq).le
  · rintro ⟨_,L,hL,hg'⟩
    have hyq : y ∈ X.S.basicOpen q :=
      basic_of_all_order_zero hx q hxq (L := L ⊓ A) ⟨hL,hy⟩ hy
        fun P hP => by_contra fun hn => (hp' P hP.2 hn).ne' (hg' P hP.1)
    exact ⟨hyq,hs,L ⊓ X.S.basicOpen q,⟨hL,hyq⟩,
      fun P hP => by rw [← he P hP.2]; exact hg' P hP.1⟩
  · rintro ⟨hyq,_,L,hL,hg'⟩
    exact ⟨ht,L ⊓ X.S.basicOpen q,⟨hL,hyq⟩,
      fun P hP => by rw [he P hP.2]; exact hg' P hP.1⟩


private theorem glueAmple (hx : IsNormal X.S) (hd : Cartier D)
    (h : ∀ x : X.S, ∃ (W : U.S.Opens) (m : ℕ) (s : X.F) (A : X.S.Opens),
      π x ∈ W ∧ 0 < m ∧ IsSection D (π ⁻¹ᵁ W) m s ∧ x ∈ A ∧ IsAffineOpen A ∧
      ∀ y : X.S, y ∈ A ↔ π y ∈ W ∧ GeneratesAt D m s y) : AmpleCartier π D := by
  refine ⟨hd,fun V x hxV => ?_⟩
  obtain ⟨W,m,s,A,hxW,hm,hs,hxA,ha,he⟩ := h x
  obtain ⟨q,hq,hxq⟩ := V.property.exists_basicOpen_le (V := W) ⟨π x,hxW⟩ hxV
  let B := U.S.basicOpen q
  have hb : IsAffineOpen B := V.property.basicOpen q
  have hh : IsSection D (π ⁻¹ᵁ B) m s :=
    hs.imp_right fun hs' P hP => hs' P (hq hP)
  have hn := ((he x).mp hxA).2.1
  have hqx : x ∈ π ⁻¹ᵁ B := hxq
  unfold B at hqx hh
  rw [π.preimage_basicOpen] at hqx hh
  obtain ⟨t,ht,ht'⟩ := strict_extend hx _ hqx hn hh
  rw [← π.preimage_basicOpen] at ht'
  refine ⟨m,t,A ⊓ π ⁻¹ᵁ B,hm,ht,⟨hxA,hxq⟩,?_,fun y => ?_⟩
  · have : IsAffine A := ha
    have := U.quasiProjective.isSeparated
    exact affine_inter_chart (f := π) (IsAffineHom.of_comp _ U.toSpec) ⟨B,hb⟩
  · refine ⟨fun hy => ⟨U.S.basicOpen_le q hy.2,
      (ht' _ (U.S.basicOpen_le q hy.2)).mpr ⟨hy.2,((he y).mp hy.1).2⟩⟩,?_⟩
    rintro ⟨hV,hy⟩
    obtain ⟨hb',hg⟩ := (ht' _ hV).mp hy
    exact ⟨(he y).mpr ⟨hq hb',hg⟩,hb'⟩

theorem ampleCartier_proj [IsNormal (line X).S] (hx : IsNormal X.S) (h : AmpleCartier π D) :
    AmpleCartier (lineMap π) (pullLinear D) := by
  refine glueAmple inferInstance (cartier_proj hx h.1) (fun x => ?_)
  obtain ⟨W,hw,hxW,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (π (proj X x)))
  obtain ⟨m,s,A,hm,hs,hxA,ha,he⟩ := h.2 ⟨W,hw⟩ _ hxW
  have hn := ((he _).mp hxA).2.1
  have hmem (y : (line X).S) : lineMap π y ∈ proj U ⁻¹ᵁ W ↔ π (proj X y) ∈ W := by
    change (lineMap π ≫ proj U) y ∈ W ↔ (proj X ≫ π) y ∈ W
    rw [line_comm]
  have : IsAffineHom (proj X) := inferInstanceAs (IsAffineHom (𝔸(Index;X.S) ↘ X.S))
  refine ⟨proj U ⁻¹ᵁ W,m,dominantFunctionFieldMap (proj X) s,proj X ⁻¹ᵁ A,
    (hmem _).mpr hxW,hm,?_,hxA,ha.preimage _,fun y => ?_⟩
  · rw [← Scheme.Hom.comp_preimage,← line_comm,Scheme.Hom.comp_preimage]
    exact section_proj hx hn hs
  · rw [hmem]
    exact (he _).trans (and_congr_right fun hy =>
      (generates_proj (x := y) hx h.1 hy hn hs).symm)

theorem ample_proj [IsNormal (line X).S] (hx : IsNormal X.S) (h : Ample π D) :
    Ample (lineMap π) (pullLinear D) := by
  obtain ⟨n,c,A,hA,rfl⟩ := h
  exact ⟨n,c,fun i => pullLinear (A i),
    fun i => ⟨(hA i).1,ampleCartier_proj hx (hA i).2⟩,by simp [map_sum]⟩

end BCHM.Bounded.Incidence
end
