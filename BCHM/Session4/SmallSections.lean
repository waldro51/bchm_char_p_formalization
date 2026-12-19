module

public import BCHM.Session4.ExPullback
public import BCHM.Session1.ChartClearing
public import BCHM.Session1.BBSections
public import BCHM.Session1.FrameRelations
public import BCHM.Session5.AmpleSums
public import BCHM.Adjunction
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}

/- The linear avoidance argument of Dilution.avoidFinite needs generation
only on the prescribed finite set, once that set contains the generic point. -/
private def vanish (x : X.S) (t : X.F) : Submodule k X.F where
  carrier := {s | ∃ a : X.S.presheaf.stalk x, a ∈ IsLocalRing.maximalIdeal _ ∧
    algebraMap (X.S.presheaf.stalk x) X.S.functionField a = t*s}
  zero_mem' := ⟨0,zero_mem _,by simp⟩
  add_mem' := by
    rintro s r ⟨a,ha,h⟩ ⟨b,hb,h'⟩
    exact ⟨a+b,add_mem ha hb,by rw [map_add,h,h',mul_add]⟩
  smul_mem' := by
    rintro c s ⟨a,ha,h⟩
    let e := (Scheme.ΓSpecIso (.of k)).inv
    let b := X.S.presheaf.germ ⊤ x (Opens.mem_top _) (X.toSpec.appTop (e c))
    have he : algebraMap (X.S.presheaf.stalk x) X.S.functionField b =
        algebraMap k X.F c := X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _
    exact ⟨b*a,Ideal.mul_mem_left _ _ ha,by rw [map_mul,he,h,Algebra.smul_def,mul_left_comm]⟩

private theorem unitOfGeneration {D : Divisor X} {s t : X.F} {x : X.S}
    (hx : IsNormal X.S) (ht : LocalEquation D x t) (hs : GeneratesAt D 1 s x) :
    s ∉ vanish x t := by
  obtain ⟨V,hv,ht0,he⟩ := ht
  obtain ⟨hs0,U,hu,hh⟩ := hs
  obtain ⟨a,ha,ha'⟩ := Session1.germ_unit_of_order_zero hx (V := V ⊓ U)
    (x := x) ⟨hv,hu⟩ (t*s) (mul_ne_zero ht0 hs0) (fun P hp => by
      have h := hh P hp.2
      rw [Nat.cast_one, one_mul,he P hp.1,add_comm] at h
      rw [ord,Scheme.ord_mul ht0 hs0]
      exact_mod_cast h)
  rintro ⟨b,hb,hb'⟩
  have h : b = a := IsFractionRing.injective _ X.S.functionField (hb'.trans ha'.symm)
  exact hb (h.symm ▸ ha)

private theorem avoidLocal [IsAlgClosed k] (hx : IsNormal X.S)
    (D : Divisor X) (hd : Cartier D) (V : Submodule k X.F)
    (hs : ∀ s ∈ V, IsSection D ⊤ 1 s)
    (S : Finset X.S) (hη : genericPoint X.S ∈ S)
    (hf : ∀ x ∈ S, ∃ s ∈ V, GeneratesAt D 1 s x) :
    ∃ H : Divisor X, 0 ≤ H ∧ (∃ s ∈ V, Principal (H-D) s) ∧
      ∀ x ∈ S, x ∉ support H := by
  choose t ht using Session1.frames_of_cartier hd
  let T := S
  let G (x : T) := (vanish x.val (t x.val)).comap V.subtype
  have hG (x : T) : G x ≠ ⊤ := by
    intro h
    obtain ⟨s,hv,hgen⟩ := hf x.val x.property
    exact unitOfGeneration hx (ht _) hgen
      (show (⟨s,hv⟩ : V) ∈ G x by rw [h]; trivial)
  obtain ⟨s,hs'⟩ := Submodule.exists_forall_notMem_of_forall_ne_top G hG
  have hn : s.val ≠ 0 := by
    intro h
    exact hs' ⟨genericPoint X.S,hη⟩
      (by rw [show s = 0 from Subtype.ext h]; exact zero_mem _)
  obtain ⟨A,hA,_⟩ := principalExists s.val hn
  refine ⟨A+D,?_,⟨s.val,s.property,by rwa [add_sub_cancel_right]⟩,?_⟩
  · intro P
    have h := (unroundedSectionTest D ⊤ 1 _ hn).mp (hs s.val s.property) P trivial
    simpa [hA.2] using h
  intro x hxS
  obtain ⟨U,hu,ht0,he⟩ := ht x
  obtain ⟨a,ha⟩ := Session1.germ_of_order_nonneg hx hu (t x * s.val) (fun P hp => by
    have h := (unroundedSectionTest D ⊤ 1 _ hn).mp (hs s.val s.property) P trivial
    rw [Nat.cast_one,one_mul,he P hp,add_comm] at h
    rw [ord,Scheme.ord_mul ht0 hn]
    exact_mod_cast h)
  have ha' : IsUnit a := by
    by_contra hua
    exact hs' ⟨x,hxS⟩ (show s.val ∈ vanish x (t x) from ⟨a,hua,ha⟩)
  intro hm
  obtain ⟨P,hP,hP'⟩ := Set.mem_iUnion₂.mp hm
  have hp : P.val ⤳ x := specializes_iff_mem_closure.mpr hP'
  have hpu := ha'.map (X.S.presheaf.stalkSpecializes hp).hom
  have h0 := Scheme.ord_algebraMap_eq_zero_of_isUnit (X := X.S) (x := P.val) hpu
  have heq : algebraMap (X.S.presheaf.stalk P.val) X.S.functionField
      (X.S.presheaf.stalkSpecializes hp a) = t x * s.val :=
    (congrArg (fun g => (g : X.S.presheaf.stalk x ⟶ X.S.functionField) a)
      (X.S.presheaf.stalkSpecializes_comp (genericPoint_specializes P.val) hp)).trans ha
  change Scheme.ord (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField
    (X.S.presheaf.stalkSpecializes hp a)) P.val = 0 at h0
  rw [heq,Scheme.ord_mul ht0 hn,add_comm] at h0
  apply Finsupp.mem_support_iff.mp hP
  rw [Finsupp.add_apply,hA.2,he P (hp.mem_open U.isOpen hu),← Int.cast_add]
  exact_mod_cast h0

/- In Session1.chart_section and Session1.local_section only a frame at
the chosen point is needed. The divisor elsewhere may be non-Cartier. -/
private theorem onChart {D : Divisor X} (hx : IsNormal X.S)
    {A : X.S.Opens} (ha : IsAffineOpen A) {x : X.S} (hxA : x ∈ A) (hd : ∃ a, LocalEquation D x a) :
    ∃ t : X.F, (∀ P : Prime X, P.val ∈ A → 0 ≤ (ord P t : ℝ) + D P) ∧
      GeneratesAt D 1 t x := by
  obtain ⟨u,B,hxB,hu,he⟩ := hd
  obtain ⟨q, hq, hxq⟩ := ha.exists_basicOpen_le (V := B) ⟨x, hxB⟩ hxA
  obtain ⟨g, hg, hz, hp⟩ := basic_boundary hx q x hxq
  obtain ⟨n, hn⟩ := clear_poles (V := X.S.basicOpen q) (W := A) D 0 u⁻¹ g
    (inv_ne_zero hu) hg (fun P h => by simp [he P (hq h), ord])
    (fun P h => by simp [hz P h]) (fun P h h' => by
      rw [Finsupp.zero_apply, add_zero]
      exact_mod_cast hp P h h')
  refine ⟨_, by simpa only [smul_zero,add_zero] using hn, mul_ne_zero (inv_ne_zero hu)
    (pow_ne_zero n hg), X.S.basicOpen q, hxq, fun P h => ?_⟩
  have e : Scheme.ord g P.val = 0 := hz P h
  rw [he P (hq h), ord, Scheme.ord_mul (inv_ne_zero hu) (pow_ne_zero _ hg),
    Scheme.ord_inv, Scheme.ord_pow, e]
  simp [ord]

private theorem extendAt {D H : Divisor X} (hx : IsNormal X.S)
    (hh : AmpleCartier π H) (V : U.S.affineOpens) (x : X.S) (hv : π x ∈ V.val)
    (hd : ∃ a, LocalEquation D x a) :
    ∃ (n : ℕ) (w : X.F) (B : X.S.Opens), x ∈ B ∧ B ≤ π ⁻¹ᵁ V.val ∧
      IsSection (D + n • H) (π ⁻¹ᵁ V.val) 1 w ∧ ∀ y ∈ B, GeneratesAt (D + n • H) 1 w y := by
  obtain ⟨m, s, A, _, hs, hxa, ha, he⟩ := hh.2 V x hv
  have hs0 := ((he x).mp hxa).2.1
  obtain ⟨t, ht, ht0, B, hxb, hb⟩ := onChart hx ha hxa hd
  have hA (P : Prime X) (hp : P.val ∈ A) : (ord P s : ℝ) + (m • H) P = 0 := by
    obtain ⟨_, W, hw, hw'⟩ := ((he _).mp hp).2
    simpa only [Finsupp.smul_apply, nsmul_eq_mul] using hw' P hw
  obtain ⟨n, hn⟩ := clear_poles (V := A) (W := π ⁻¹ᵁ V.val) D (m • H) t s ht0 hs0 ht hA
    (fun P hp h => by
      rw [Finsupp.smul_apply, nsmul_eq_mul]
      exact generator_boundary hs0 hs P hp (fun hg => h ((he _).mpr ⟨hp,hg⟩)))
  have hw := mul_ne_zero ht0 (pow_ne_zero n hs0)
  refine ⟨n * m, t * s ^ n, A ⊓ B, ⟨hxa,hxb⟩, fun y hy => ((he y).mp hy.1).1, ?_, ?_⟩
  · rw [unroundedSectionTest _ _ _ _ hw, mul_smul]
    simpa only [Nat.cast_one, one_mul] using hn
  · intro y hy
    refine ⟨hw, A ⊓ B, hy, fun P hp => ?_⟩
    have h1 := hb P hp.2
    have h2 := hA P hp.1
    rw [Nat.cast_one, one_mul] at h1
    rw [Nat.cast_one, one_mul, mul_smul, Finsupp.add_apply, Finsupp.smul_apply,
      nsmul_eq_mul, ord, Scheme.ord_mul ht0 (pow_ne_zero _ hs0), Scheme.ord_pow]
    push_cast at h2 ⊢
    unfold ord at h1 h2
    linarith [congrArg (fun z : ℝ => (n : ℝ) * z) h2]

private theorem pushFrame (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {H : Divisor Y} (hh : Cartier H) (hd : PushesTo a H D)
    (y : Y.S) (hi : ∃ A : X.S.Opens, a.f y ∈ A ∧ IsIso (a.f ∣_ A)) :
    ∃ t, LocalEquation D (a.f y) t := by
  obtain ⟨A,ha,hu⟩ := hi
  obtain ⟨O,f,hO,hf,ho⟩ := hh y
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  let V : X.S.Opens := ⟨(a.f '' (O : Set Y.S)ᶜ)ᶜ,(a.f.isClosedMap _ O.isOpen.isClosed_compl).isOpen_compl⟩
  have hv : a.f y ∈ V := by
    rintro ⟨z,hz,he⟩
    let y' : a.f ⁻¹ᵁ A := ⟨y,ha⟩
    let z' : a.f ⁻¹ᵁ A := ⟨z,show a.f z ∈ A from he.symm ▸ ha⟩
    have hyz : (a.f ∣_ A) y' = (a.f ∣_ A) z' := by
      apply Subtype.ext
      exact (morphismRestrict_base_coe a.f A y').trans
        (he.symm.trans (morphismRestrict_base_coe a.f A z').symm)
    have : y = z := congrArg Subtype.val ((a.f ∣_ A).homeomorph.injective hyz)
    exact hz (this ▸ hO)
  refine ⟨a.pull.symm f,V,hv,(map_ne_zero _).mpr hf,fun Q hQ => ?_⟩
  obtain ⟨F,hF⟩ := (a.primeOver hx Q).exists
  have hFO : F.val ∈ O := by
    by_contra hn
    exact hQ ⟨_,hn,hF⟩
  rw [← a.ord_pull hx hy F Q hF,a.pull.apply_symm_apply,← hd Q F hF,ho _ hFO]

private theorem raiseAt {A D : Divisor X} {x : X.S} {s t : X.F}
    (hs : IsSection D ⊤ 1 s) (hsg : GeneratesAt D 1 s x)
    (ht : IsSection A ⊤ 1 t) (htg : GeneratesAt A 1 t x) (n : ℕ) :
    IsSection (D+n • A) ⊤ 1 (s*t^n) ∧ GeneratesAt (D+n • A) 1 (s*t^n) x := by
  obtain ⟨hs0,B,hB,hb⟩ := hsg
  obtain ⟨ht0,C,hC,hc⟩ := htg
  have hne := mul_ne_zero hs0 (pow_ne_zero n ht0)
  have he (P : Prime X) : (ord P (s*t^n) : ℝ) + (1 : ℕ) * (D+n • A) P =
      ((ord P s : ℝ) + (1 : ℕ)* D P) + (n : ℝ)*((ord P t : ℝ) + (1 : ℕ)* A P) := by
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,ord,Scheme.ord_mul hs0
      (pow_ne_zero _ ht0),Scheme.ord_pow]
    unfold ord
    push_cast
    ring
  refine ⟨(unroundedSectionTest _ _ _ _ hne).mpr (fun P hP => ?_),hne,B ⊓ C,⟨hB,hC⟩,
    fun P hP => ?_⟩
  · rw [he]
    exact add_nonneg ((unroundedSectionTest _ _ _ _ hs0).mp hs P hP)
      (mul_nonneg (Nat.cast_nonneg _) ((unroundedSectionTest _ _ _ _ ht0).mp ht P hP))
  · rw [he,hb P hP.1,hc P hP.2,mul_zero,add_zero]

variable [IsAlgClosed k]

/-- Some multiple of the ample class minus a fixed Cartier divisor has
a section missing every prescribed point of the small isomorphism locus. -/
theorem smallSections (a : Modification Y X) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hs : Small a) (hu : IsAffine U.S) {A : Divisor X} {A' : Divisor Y}
    (ha : AmpleCartier π A) (hg : Generated π A) (ha' : Cartier A') (hA : PushesTo a A' A)
    (H : Divisor Y) (hh : Cartier H) (S : Finset Y.S)
    (hS : ∀ y ∈ S, IsRegularLocalRing (X.S.presheaf.stalk (a.f y))) :
    ∃ (n : ℕ) (F : Divisor Y), 0 ≤ F ∧ LinEq F (-H + n • A') ∧
      ∀ y ∈ S, y ∉ support F := by
  obtain ⟨D,hd,_⟩ := pushforwardUnique a hx hy (-H)
  let T := insert (genericPoint Y.S) S
  let V : U.S.affineOpens := ⟨⊤,isAffineOpen_top U.S⟩
  have aux (y : T) : ∃ (n : ℕ) (s : X.F), IsSection (D + n • A) ⊤ 1 s ∧
      GeneratesAt (D + n • A) 1 s (a.f y.val) := by
    have hi : Order.coheight (a.f y.val) ≤ 2 ∨
        IsRegularLocalRing (X.S.presheaf.stalk (a.f y.val)) := by
      rcases Finset.mem_insert.mp y.property with he|he
      · obtain ⟨x,hx⟩ := Resolution.surjective a (genericPoint X.S)
        have htop : a.f (genericPoint Y.S) = genericPoint X.S := by
          have hh := (genericPoint_specializes x).map a.f.continuous
          rw [hx] at hh
          exact (hh.antisymm (genericPoint_specializes _)).eq
        left
        rw [he,htop,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _]
        exact bot_le
      · exact Or.inr (hS _ he)
    obtain ⟨n,s,B,hB,_,hsec,hgen⟩ := extendAt hx ha V (a.f y.val) trivial
      (pushFrame a hx hy (cartier_neg hh) hd _ (smallIsoAt a hy hx hs _ hi))
    exact ⟨n,s,by simpa [V] using hsec,hgen _ hB⟩
  choose n s hsec hgen using aux
  let N := Finset.univ.sup n
  have hcart : Cartier (-H + N • A') := by
    apply cartier_add (cartier_neg hh)
    induction N with
    | zero => rw [zero_smul]; exact (restrict_zero (𝟙 Y.S)).1
    | succ n ih => rw [succ_nsmul]; exact cartier_add ih ha'
  let G := -H + N • A'
  have hpush : PushesTo a G (D+N • A) := by
    intro P E hE
    simp only [G,Finsupp.add_apply,Finsupp.smul_apply,hd P E hE,hA P E hE]
  have gen (y : T) : ∃ t ∈ BB.sectionSpace hy G, GeneratesAt G 1 t y.val := by
    obtain ⟨t,ht,htg⟩ := hg.2 V (a.f y.val) trivial
    have ht' : IsSection A ⊤ 1 t := by simpa [V] using ht
    have hle : n y ≤ N := Finset.le_sup (f := n) (Finset.mem_univ y)
    obtain ⟨u,hu',hu''⟩ : ∃ u, IsSection (D+N • A) ⊤ 1 u ∧
        GeneratesAt (D+N • A) 1 u (a.f y.val) := by
      have he : D + n y • A + (N - n y) • A = D + N • A := by
        rw [add_assoc,← add_smul,Nat.add_sub_of_le hle]
      exact ⟨_,he ▸ raiseAt (hsec y) (hgen y) ht' htg (N-n y)⟩
    obtain ⟨hne,W,hW,hgW⟩ := hu''
    have hne' : a.pull u ≠ 0 := (map_ne_zero _).mpr hne
    refine ⟨a.pull u,?_,hne',a.f ⁻¹ᵁ W,hW,fun E hE => ?_⟩
    · change IsSection G ⊤ 1 (a.pull u)
      apply (unroundedSectionTest _ _ _ _ hne').mpr
      intro E _
      let P : Prime X := ⟨_,hs E⟩
      rw [a.ord_pull hx hy E P rfl,hpush P E rfl]
      exact (unroundedSectionTest _ _ _ _ hne).mp hu' P trivial
    · let P : Prime X := ⟨_,hs E⟩
      rw [a.ord_pull hx hy E P rfl,hpush P E rfl]
      exact hgW P hE
  obtain ⟨F,hF,⟨f,_,hf⟩,havoid⟩ := avoidLocal hy G hcart (BB.sectionSpace hy G)
    (fun _ h => h) T (Finset.mem_insert_self ..) (fun y h => gen ⟨y,h⟩)
  exact ⟨N,F,hF,⟨f,hf⟩,fun y h => havoid y (Finset.mem_insert_of_mem h)⟩

end BCHM.Session4
end
end
