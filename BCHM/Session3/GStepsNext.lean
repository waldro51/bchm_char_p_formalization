module

public import BCHM.Numerical
public import BCHM.Divisors
import BCHM.Session1.CurveBounds
import BCHM.Session1.BBRestriction
import BCHM.Session1.ProjectiveAmple
import BCHM.Session2.Sections
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-!
Composing relative ample classes. Over one section chart of the ample
divisor on the base we can clear poles of the upper generator along
the complement, then use compactness to get a uniform numerical bound.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1
variable {k : Type u} [Field k] {X Y U : Variety k} {a : Modification X Y}
  {q : Y.S ⟶ U.S} {D H : Divisor X} {A : Divisor Y}

private theorem order_of_base_section (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hc : Cartier A) (hp : PullsTo a A H) {s : Y.F} (hs : s ≠ 0)
    {V : Y.S.Opens} {m : ℕ} (hsec : IsSection A V m s) (P : Prime X)
    (hP : a.f P.val ∈ V) :
    (GeneratesAt A m s (a.f P.val) → (ord P (a.pull s) : ℝ) + (m • H) P = 0) ∧
    (¬ GeneratesAt A m s (a.f P.val) → 0 < (ord P (a.pull s) : ℝ) + (m • H) P) := by
  have hP' : PullbackCoeff a (m • A) P ((m • H) P) := by
    have h0 : PullbackCoeff a 0 P 0 :=
      ⟨⊤, 0, Fin.elim0, Fin.elim0, trivial, fun i => Fin.elim0 i, by simp, by simp⟩
    simpa [Nat.cast_smul_eq_nsmul, Finsupp.smul_apply,nsmul_eq_mul] using
      h0.add_smul (hp P) (m : ℝ)
  constructor
  · rintro ⟨_, O, hO, ho⟩
    have he : EquationOn (m • A) O s⁻¹ := by
      refine ⟨inv_ne_zero hs, fun Q hQ => ?_⟩
      rw [Finsupp.smul_apply, nsmul_eq_mul, ord, Scheme.ord_inv, Int.cast_neg]
      exact eq_neg_of_add_eq_zero_right (ho Q hQ)
    rw [hP'.unique (he.pullCoeff a P hO) hy, map_inv₀, ord, ord, Scheme.ord_inv,
      Int.cast_neg, add_neg_cancel]
  · intro h
    obtain ⟨O, t, hO, ht, ho⟩ := Comparison.cartierNat hc m (a.f P.val)
    let W := V ⊓ O
    have ha : a.f P.val ∈ W := ⟨hP,hO⟩
    have : Nonempty W := ⟨⟨_,ha⟩⟩
    have he : EquationOn (m • A) O t := ⟨ht, ho⟩
    have eqn (Q : Prime Y) (hQ : Q.val ∈ W) :
        (ord Q s : ℝ) + m*A Q = (ord Q (s*t) : ℝ) := by
      have hh := ho Q hQ.2
      rw [Finsupp.smul_apply, nsmul_eq_mul] at hh
      rw [hh, ord, ord, ord,
        Scheme.ord_mul hs ht, Int.cast_add]
    obtain ⟨u, hu, _⟩ := regularInCodimensionOne hy W (s*t) (fun Q hQ => by
      have hh := (unroundedSectionTest A V _ _ hs).mp hsec Q hQ.1
      rw [eqn Q hQ] at hh
      exact_mod_cast hh)
    let z := Y.S.presheaf.germ W (a.f P.val) ha u
    have hn : ¬ IsUnit z := by
      intro hz
      refine h ⟨hs, Y.S.basicOpen u, (Y.S.mem_basicOpen u _ ha).mpr hz, fun Q hQ => ?_⟩
      have hw := Y.S.basicOpen_le u hQ
      rw [eqn Q hw, ← hu, ord]
      exact_mod_cast Scheme.ord_eq_zero_of_mem_basicOpen (⟨Q.val,hw⟩ : W) hQ
    have := primeStalkDVR hx P
    have hm : a.f.stalkMap P.val z ∈ IsLocalRing.maximalIdeal _ := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun hz => hn ((isUnit_map_iff (a.f.stalkMap P.val).hom z).mp hz)
    have hv : algebraMap _ X.S.functionField (a.f.stalkMap P.val z) = a.pull (s*t) := by
      rw [a.pull_stalk]
      unfold z
      rw [Y.S.algebraMap_germ_eq_germToFunctionField ha, hu]
    have hne : a.f.stalkMap P.val z ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hv
      exact (map_ne_zero_iff a.pull a.pull.injective).mpr (mul_ne_zero hs ht) hv.symm
    have hpos := zero_lt_one.trans_le ((Scheme.mem_maximalIdeal_iff_one_le_ord hne).mp hm)
    rw [hv, map_mul, Scheme.ord_mul ((map_ne_zero_iff a.pull a.pull.injective).mpr hs)
      ((map_ne_zero_iff a.pull a.pull.injective).mpr ht)] at hpos
    rw [hP'.unique (he.pullCoeff a P hO) hy]
    exact_mod_cast hpos

private theorem composite_local (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (ha : AmpleCartier q A) (hd : AmpleCartier a.f D)
    (hp : PullsTo a A H) (x : X.S) :
    ∃ (V : U.S.affineOpens) (B : X.S.Opens) (l n : ℕ) (v : X.F),
      0 < l ∧ x ∈ B ∧ B ≤ (a.f ≫ q) ⁻¹ᵁ V.val ∧
      IsSection (l • D + n • H) ((a.f ≫ q) ⁻¹ᵁ V.val) 1 v ∧
      ∀ y ∈ B, GeneratesAt (l • D + n • H) 1 v y := by
  obtain ⟨V, hv, hvx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show q (a.f x) ∈ (⊤ : U.S.Opens) from trivial)
  obtain ⟨m, s, W, _, hs, hxw, hw, he⟩ := ha.2 ⟨V,hv⟩ (a.f x) hvx
  have hs0 := ((he _).mp hxw).2.1
  let g := a.pull s
  have hg : g ≠ 0 := (map_ne_zero_iff a.pull a.pull.injective).mpr hs0
  obtain ⟨l, u, B, hl, hu, hb, _, hB⟩ := hd.2 ⟨W,hw⟩ x hxw
  have hu0 := ((hB _).mp hb).2.1
  have hz (P : Prime X) (hP : P.val ∈ a.f ⁻¹ᵁ W) :
      (ord P g : ℝ) + (m • H) P = 0 := by
    obtain ⟨h1,h2⟩ := (he _).mp hP
    exact (order_of_base_section hx hy ha.1 hp hs0 hs P h1).1 h2
  have hle (P : Prime X) (hP : P.val ∈ a.f ⁻¹ᵁ W) :
      0 ≤ (ord P u : ℝ) + (l • D) P := by
    rw [Finsupp.smul_apply,nsmul_eq_mul]
    exact (unroundedSectionTest _ _ _ _ hu0).mp hu P hP
  obtain ⟨r, hr⟩ := clear_poles (V := a.f ⁻¹ᵁ W) (W := (a.f ≫ q) ⁻¹ᵁ V)
    (l • D) (m • H) u g hu0 hg hle hz fun P hP hnot =>
      (order_of_base_section hx hy ha.1 hp hs0 hs P hP).2
        (fun hgen => hnot ((he _).mpr ⟨hP,hgen⟩))
  have hn := mul_ne_zero hu0 (pow_ne_zero r hg)
  refine ⟨⟨V,hv⟩, B, l, r*m, u*g^r, hl, hb,
    fun y hy => ((he _).mp ((hB y).mp hy).1).1, ?_, ?_⟩
  · exact (unroundedSectionTest _ _ _ _ hn).mpr (by simpa only [mul_smul, Nat.cast_one,
      one_mul] using hr)
  intro y hy
  obtain ⟨hyw, _, T, hyt, ht⟩ := (hB y).mp hy
  refine ⟨hn, T ⊓ a.f ⁻¹ᵁ W, ⟨hyt,hyw⟩, fun P hP => ?_⟩
  have hz' := hz P hP.2
  have ht' := ht P hP.1
  rw [Finsupp.smul_apply,nsmul_eq_mul] at hz'
  rw [ord, Scheme.ord_mul hu0 (pow_ne_zero _ hg), Scheme.ord_pow, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, Nat.cast_one, one_mul, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
  unfold ord at hz' ht'
  linarith [congrArg (fun t : ℝ => r * t) hz']

private theorem bound_composite [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (ha : AmpleCartier q A) (hd : AmpleCartier a.f D)
    (hp : PullsTo a A H) (hh : Cartier H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ C : Curve X, C.Vertical (a.f ≫ q) →
      0 ≤ degree C D + M * degree C H := by
  choose V B l n v hl hxB hb hs hg using composite_local hx hy ha hd hp
  have := X.compact
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (B x : Set X.S)) (fun x => (B x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hxB x⟩)
  refine ⟨(S.sup n : ℕ), Nat.cast_nonneg _, fun C hc => ?_⟩
  obtain ⟨x,hxS,he⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ (C.f (genericPoint C.T.S))))
  have hc' (y : C.T.S) : C.f y ∈ (a.f ≫ q) ⁻¹ᵁ (V x).val := by
    change (a.f ≫ q) (C.f y) ∈ (V x).val
    rw [hc y (genericPoint C.T.S)]
    exact hb x he
  obtain ⟨G,hG⟩ := restrictCartier_exists hx C.f hd.1
  obtain ⟨E,hE⟩ := restrictCartier_exists hx C.f hh
  have hn := degree_of_section hx C (restrict_add (restrict_nat hG (l x)) (restrict_nat hE (n x)))
    hc' (hs x) (hg x _ he)
  rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
    ← degree_cartier hx C hG, ← degree_cartier hx C hE] at hn
  have hH : 0 ≤ degree C H := by
    by_cases hv : C.Vertical a.f
    · exact (Session4.degreePullConstant a hy hx C hv (realCartier ha.1) hp).ge
    unfold Curve.Vertical at hv
    push Not at hv
    rw [Session4.degreePullNonconstant a hy hx C hv (realCartier ha.1) hp]
    exact (ample_degree hy ha (C := Session4.curveImage a C hv) hc).le
  have hlo : (n x : ℝ) ≤ (l x : ℝ) * (S.sup n : ℕ) :=
    (Nat.cast_le.mpr (Finset.le_sup hxS)).trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by exact_mod_cast hl x))
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr (hl x) : (0 : ℝ) < l x)
  rw [mul_add, ← mul_assoc]
  exact hn.trans (add_le_add_right (mul_le_mul_of_nonneg_right hlo hH) _)

private theorem base_lower [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (ha : Ample q A) (hr : Restricts a.f A H) :
    ∃ (A₀ : Divisor Y) (H₀ : Divisor X) (c : ℝ), 0 < c ∧ AmpleCartier q A₀ ∧
      PullsTo a A₀ H₀ ∧ Cartier H₀ ∧ ∀ C : Curve X, C.Vertical (a.f ≫ q) →
      c * degree C H₀ ≤ degree C H := by
  obtain ⟨r,d,D,hD,e⟩ := ha
  obtain ⟨H₀,hp,hc⟩ := (hD 0).2.1.pull hy a
  refine ⟨D 0,H₀,d 0,(hD 0).1,(hD 0).2,hp,hc,fun C hv => ?_⟩
  obtain ⟨n,c,L,G,h,he,hg⟩ := hr
  have hc' (E : Fin n → Divisor C.T) (he' : ∀ i, RestrictsCartier (C.f ≫ a.f) (L i) (E i)) :
      degree C H = total C.T (∑ i, c i • E i) :=
    degree_value hx C ⟨n,c,G,E,fun i => restrictCartierThrough hy (h i) (he' i),hg,rfl⟩
  by_cases hcv : C.Vertical a.f
  · have hz (i) : RestrictsCartier (C.f ≫ a.f) (L i) 0 := by
      obtain ⟨O,t,ho,ht,hu⟩ := (h i).1 (a.f (C.f (genericPoint C.T.S)))
      refine ⟨(h i).1, ?_, t, 1, ⟨O,ho,ht,hu⟩, one_ne_zero, fun P =>
        ⟨t, 1, ⟨O, ?_, ht, hu⟩, ⟨1, by rw [map_one, div_self ht], map_one _⟩,
          one_ne_zero, by simp [ord]⟩⟩
      · exact fun _ => ⟨⊤, 1, trivial, one_ne_zero, fun P _ => by simp [ord]⟩
      · change a.f (C.f P.val) ∈ O
        rw [hcv _ (genericPoint C.T.S)]
        exact ho
    rw [Session4.degreePullConstant a hy hx C hcv (realCartier (hD 0).2.1) hp,
      hc' (fun _ => 0) hz]
    simp
  unfold Curve.Vertical at hcv
  push Not at hcv
  let F := Session4.curveImage a C hcv
  have hf : F.Vertical q := hv
  choose E hE using fun i => restrictCartier_exists hy F.f (h i).1
  have he' : degree C H = degree F A :=
    (hc' E hE).trans (degree_value hy F ⟨n,c,L,E,hE,he,rfl⟩).symm
  rw [he', Session4.degreePullNonconstant a hy hx C hcv (realCartier (hD 0).2.1) hp, e,
    degree_sum hy F _ _ (fun i => realSmul (realCartier (hD i).2.1) _)]
  simp only [fun i => degree_smul hy F (realCartier (hD i).2.1) (d i)]
  exact Finset.single_le_sum (f := fun i => d i * degree F (D i))
    (fun i _ => mul_nonneg (hD i).1.le (ample_degree hy (hD i).2 hf).le)
    (Finset.mem_univ 0)

private theorem composite_nef [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hπ : ProjectiveOver (a.f ≫ q)) (hd : Ample a.f D) (ha : Ample q A)
    (hr : Restricts a.f A H) (hh : RCartier H) :
    ∃ M : ℝ, 0 < M ∧ Nef (a.f ≫ q) (D + M • H) := by
  obtain ⟨E,P,c,hc,he,hp,hh',hll⟩ := base_lower hx hy ha hr
  have hd' := ampleReal hd
  obtain ⟨r,d,L,hL,eq⟩ := hd
  choose m hm hb using fun i => bound_composite hx hy he (hL i).2 hp hh'
  let t := 1 + ∑ i, d i * m i
  have ht : 0 < t := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg
    fun i _ => mul_nonneg (hL i).1.le (hm i))
  refine ⟨t/c, div_pos ht hc, (nefCurveCriterion (a.f ≫ q) hπ hx _
    (realAdd hd' (realSmul hh _))).mpr fun C hv => ?_⟩
  have hP : 0 ≤ degree C P := by
    by_cases hh : C.Vertical a.f
    · exact (Session4.degreePullConstant a hy hx C hh (realCartier he.1) hp).ge
    unfold Curve.Vertical at hh
    push Not at hh
    rw [Session4.degreePullNonconstant a hy hx C hh (realCartier he.1) hp]
    exact (ample_degree hy he (C := Session4.curveImage a C hh) hv).le
  have hne : 0 ≤ degree C D + t * degree C P := by
    rw [eq, degree_sum hx C _ _ (fun i => realSmul (realCartier (hL i).2.1) _)]
    have haux : 0 ≤ ∑ i, d i * (degree C (L i) + m i * degree C P) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hL i).1.le (hb i C hv)
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul] at haux
    simp only [t, add_mul, one_mul, fun i => degree_smul hx C (realCartier (hL i).2.1) (d i)]
    linarith
  rw [linearDegree hx C D H _ hd' hh]
  have hh' := mul_le_mul_of_nonneg_left (hll C hv) (div_pos ht hc).le
  rw [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at hh'
  exact hne.trans (add_le_add_right hh' _)

private theorem scale_ample {π : X.S ⟶ U.S} (hd : Ample π D) {t : ℝ} (ht : 0 < t) :
    Ample π (t • D) := by
  obtain ⟨n,c,L,hl,rfl⟩ := hd
  exact ⟨n,fun i => t*c i,L,fun i => ⟨mul_pos ht (hl i).1,(hl i).2⟩,
    by simp only [Finset.smul_sum, mul_smul]⟩

theorem composite_ample [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hπ : ProjectiveOver (a.f ≫ q)) (hd : Ample a.f D) (ha : Ample q A)
    (hr : Restricts a.f A H) (hh : RCartier H) :
    ∃ M : ℝ, 0 < M ∧ Ample (a.f ≫ q) (D + M • H) := by
  obtain ⟨L,hl,_⟩ := effectiveAmple hx hπ
  obtain ⟨ε,hε,he⟩ := ampleOpen a.f a.projective hx D L hd (realCartier hl.1)
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have hd' := he (-t) (by rw [abs_neg, abs_of_pos ht]; exact half_lt_self hε)
  obtain ⟨M,hm,hnef⟩ := composite_nef hx hy hπ hd' ha hr hh
  have h := ampleAddNef _ hπ hx _ _ (scale_ample (ampleOfCartier hl) ht) hnef
  refine ⟨M,hm,?_⟩
  rwa [neg_smul, ← add_assoc, add_left_comm, add_neg_cancel, add_zero] at h

theorem ample_before [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hπ : ProjectiveOver (a.f ≫ q)) (hd : Ample a.f D) (ha : Ample q A)
    {r : ℝ} (hr : 0 < r) (hp : Restricts a.f A (D + r • H)) (hh : RCartier H) :
    ∃ u : ℝ, 0 < u ∧ u < r ∧ Ample (a.f ≫ q) (D + u • H) := by
  obtain ⟨M,hm,hM⟩ := composite_ample hx hy hπ hd ha hp (realAdd (ampleReal hd) (realSmul hh _))
  have ht : 0 < 1 + M := add_pos one_pos hm
  refine ⟨(1+M)⁻¹ * (M*r), mul_pos (inv_pos.mpr ht) (mul_pos hm hr), ?_, ?_⟩
  · rw [inv_mul_lt_iff₀ ht, add_mul, one_mul]
    exact lt_add_of_pos_left _ hr
  have he : D + M • (D + r • H) = (1+M) • D + (M*r) • H := by
    rw [add_smul, one_smul, smul_add, mul_smul, add_assoc]
  rw [he] at hM
  simpa only [smul_add, inv_smul_smul₀ ht.ne', ← mul_smul] using
    scale_ample hM (inv_pos.mpr ht)

end BCHM.Graphs
end
end
