module

public import BCHM.Types.Directed
import BCHM.Session2.ResolutionStalk
import BCHM.Session5.DesRestriction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective

/-! Relative numerical ranks along a run. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Directed
variable {k : Type u} [Field k] {X Y W U : Variety k} {s t : Stage U} {v : ℝ}

private theorem restrict_generic (a : Modification X Y) (z : Y.F) :
    RestrictsFunction a.f z (a.pull z) := by
  have he : a.f (genericPoint X.S) = genericPoint Y.S := by
    obtain ⟨x, hx⟩ := Resolution.surjective a (genericPoint Y.S)
    have hs : a.f (genericPoint X.S) ⤳ genericPoint Y.S :=
      hx ▸ (genericPoint_specializes x).map a.f.continuous
    exact (hs.antisymm (genericPoint_specializes _)).eq
  have hid (T : Variety k) (u : T.F) :
      T.S.presheaf.stalkSpecializes (specializes_refl (genericPoint T.S)) u = u := by
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have hu : ∃ u : Y.S.presheaf.stalk (a.f (genericPoint X.S)),
      algebraMap _ Y.S.functionField u = z := by rw [he]; exact ⟨z, hid Y z⟩
  obtain ⟨u, hu⟩ := hu
  exact ⟨u, hu, by rw [← hu, Resolution.stalk_comm]; exact (hid X _).symm⟩

theorem restrict_pull (a : Modification X Y) (hn : IsNormal X.S) (hm : IsNormal Y.S)
    {D : Divisor Y} {G : Divisor X} (hd : Cartier D) (hg : PullsTo a D G) :
    RestrictsCartier a.f D G := by
  obtain ⟨V, t, hv, ht, he⟩ := hd (a.f (genericPoint X.S))
  refine ⟨hd, NV.pullCartier hm hn hd hg, t, a.pull t, ⟨V, hv, ht, he⟩,
    (map_ne_zero _).mpr ht, ?_⟩
  intro P
  obtain ⟨A, z, ha, hz, h⟩ := hd (a.f P.val)
  have he' : LocalEquation D (a.f P.val) z := ⟨A, ha, hz, h⟩
  obtain ⟨O, ho, _, hu⟩ := NV.pullEquation hm hn hd hg he'
  refine ⟨z, a.pull (z/t), he', restrict_generic _ _, (map_ne_zero _).mpr
    (div_ne_zero hz ht), ?_⟩
  rw [← map_mul, mul_div_cancel₀ _ ht]
  exact hu P ho

private theorem vertical_zero [IsAlgClosed k] (a : Modification X Y)
    (hn : IsNormal X.S) (hm : IsNormal Y.S) {D : Divisor Y} {G : Divisor X}
    (hd : RCartier D) (hg : PullsTo a D G) (hc : RCartier G)
    (C : Curve X) (hv : C.Vertical a.f) : degree C G = 0 := by
  have hr := NV.pullRestricts hm hn hg C.f (NV.restrictsConstant (g := C.f ≫ a.f) hv hd)
  simpa using (degreeRestriction C G hc hn).2 0 hr

private theorem coordinates_sum {π : X.S ⟶ U.S} (c : CartierCoordinates π)
    (z : Fin c.rank → ℝ) : c.coord (∑ i, z i • c.basis i) = z := by
  funext j
  simp [map_sum, Finset.sum_apply, c.independent]

private def coordMap (c : CartierCoordinates s.π) {m : ℕ} (D : Fin m → Divisor s.X) :=
  c.coord.comp (Fintype.linearCombination ℝ D)

private theorem rank_le (c : CartierCoordinates s.π) (d : CartierCoordinates t.π)
    (D : Fin d.rank → Divisor s.X) (hi : Function.Injective (coordMap c D)) :
    d.rank ≤ c.rank := by
  simpa using LinearMap.finrank_le_finrank_of_injective hi

private theorem rank_small [IsAlgClosed k] (w : Wall s t v) (hs : Small w.f)
    (c : CartierCoordinates s.π) (d : CartierCoordinates t.π) : d.rank ≤ c.rank := by
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  have he : ∀ E : Prime w.W, w.f.f (w.a.f E.val) = w.g.f (w.b.f E.val) :=
    fun E => congrArg (fun f : w.W.S ⟶ w.Z.S => f E.val) w.comm
  let φ : BirationalContraction t.π :=
    { Y := s.X, normal := hx, ρ := s.π, projective := s.proj, W := w.W
      normalW := w.normal, a := w.b, b := w.a
      overBase := by rw [← w.left, ← w.right, ← Category.assoc, ← w.comm, Category.assoc]
      noExtraction := fun E h => Resolution.coheight_one w.g w.cg.2.1 _
        (by rw [← he E]; exact hs ⟨_, h⟩) }
  have hsmall : SmallMap φ := fun E h => Resolution.coheight_one w.f w.cf.2.1 (w.a.f E.val)
    (by rw [he E]; exact w.small ⟨_, h⟩)
  choose D hD using fun i => (transformUnique hy φ (d.basis i)).exists
  apply rank_le c d D
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  change c.coord (∑ i, z i • D i) = 0 at hz
  have ht : TransformsTo φ (∑ i, z i • d.basis i) (∑ i, z i • D i) := by
    intro E P Q hp hq
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hD i E P Q hp hq]
  have h0 : TransformsTo φ 0 0 := fun _ _ _ _ _ => rfl
  have hnum := (smallNumerical t.π t.proj hy φ hsmall t.fac s.fac _ _ _ _ ht h0).1.mpr
    ((c.detects _ _ (realCartierOfFactorial s.fac _) (realCartierOfFactorial s.fac _)).mpr
      (hz.trans (map_zero _).symm))
  simpa only [coordinates_sum, map_zero] using
    (d.detects _ _ (realCartierOfFactorial t.fac _) (realCartierOfFactorial t.fac _)).mp hnum

/-- When the right leg is an isomorphism, identify the contraction with
a modification of the next stage. -/
private def contraction (w : Wall s t v) [IsIso w.g.f] : Modification s.X t.X where
  f := w.f.f ≫ inv w.g.f
  projective := ⟨IsProjectiveMorphism.of_iso (Iso.refl _) (asIso w.g.f).symm
    (by simp) w.f.projective.1, by
      rw [Category.assoc, ← w.g.projective.2, IsIso.inv_hom_id_assoc, w.f.projective.2]⟩
  pull := w.g.pull.symm.trans w.f.pull
  generic := by
    rw [← cancel_mono w.g.f, Category.assoc, Category.assoc w.f.f, IsIso.inv_hom_id, Category.comp_id,
      w.f.generic, Category.assoc, w.g.generic, ← Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    exact RingHom.ext fun z => by simp


private theorem num_trivial_of_pull [IsAlgClosed k] (a : Modification s.X t.X)
    (he : a.f ≫ t.π = s.π) {D : Divisor t.X} {G : Divisor s.X}
    (hres : Restricts a.f D G) (hz : NumEq s.π G 0) : NumEq t.π D 0 := by
  have hD := realCartierOfFactorial t.fac D
  have hG := realCartierOfFactorial s.fac G
  rw [NumEq, sub_zero] at hz ⊢
  refine ⟨hD, fun C hv => ?_⟩
  have hc : C.cls ∈ ConeOn t.π (Set.range a.f) := by
    rw [Set.range_eq_univ.mpr (Resolution.surjective a)]
    apply subset_closure
    exact ⟨1, fun _ => C, fun _ => 1, fun _ => ⟨hv, Set.subset_univ _, zero_le_one⟩, by simp⟩
  obtain ⟨β, hβ, hp⟩ := pushClosedCone t.pair.1.2.1.1 s.pair.1.2.1.1 t.π t.proj
    a.f a.projective C.cls hc
  rw [he] at hβ
  have hzero : β G = 0 := by
    refine closure_minimal ?_ (isClosed_eq (continuous_apply G) continuous_const) hβ
    rintro _ ⟨n, C', r, hc', rfl⟩
    change (∑ i, r i • (C' i).cls) G = 0
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by simp [Curve.cls, hG, hz.2 _ (hc' i).1]
  simpa [Curve.cls, hD] using (hp _ _ hres).symm.trans hzero

private theorem rank_divisorial [IsAlgClosed k] (w : Wall s t v) [IsIso w.g.f]
    (c : CartierCoordinates s.π) (d : CartierCoordinates t.π) : d.rank < c.rank := by
  let a := contraction w
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  have he : a.f ≫ t.π = s.π := by
    change (w.f.f ≫ inv w.g.f) ≫ t.π = s.π
    rw [← w.right, Category.assoc, IsIso.inv_hom_id_assoc, w.left]
  choose G hg _ _ using fun i =>
    pullbackExists hy hx a (d.basis i) (NV.realOfCartier (d.cartier i))
  have hinj : Function.Injective (coordMap c G) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    change c.coord (∑ i, z i • G i) = 0 at hz
    have hn := (c.detects (∑ i, z i • G i) 0 (realCartierOfFactorial s.fac _)
      (realCartierOfFactorial s.fac _)).mpr (hz.trans (map_zero _).symm)
    have hr : Restricts a.f (∑ i, z i • d.basis i) (∑ i, z i • G i) :=
      ⟨d.rank, z, d.basis, G, fun i => restrict_pull a hx hy (d.cartier i) (hg i), rfl, rfl⟩
    have ht := num_trivial_of_pull a he hr hn
    simpa only [coordinates_sum, map_zero] using
      (d.detects _ _ (realCartierOfFactorial t.fac _) (realCartierOfFactorial t.fac _)).mp ht
  refine (rank_le c d G hinj).lt_of_ne ?_
  intro heq
  have hsur : Function.Surjective (coordMap c G) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [heq])).mp hinj
  obtain ⟨H, hH, hn, _⟩ := w.rank
  obtain ⟨z, hz⟩ := hsur (c.coord H)
  change c.coord (∑ i, z i • G i) = c.coord H at hz
  have hnum := (c.detects H _ hH (realCartierOfFactorial s.fac _)).mpr hz.symm
  apply hn
  rw [NumEq, sub_zero]
  refine ⟨hH, fun C hv => ?_⟩
  have hv' : C.Vertical s.π := by
    rw [← w.left]
    exact fun x y => congrArg w.q (hv x y)
  have hv'' : C.Vertical a.f := fun x y => congrArg (inv w.g.f) (hv x y)
  have hlin := linearDegree hx C H (∑ i, z i • G i) (-1) hH (realCartierOfFactorial s.fac _)
  have hzero := vertical_zero a hx hy (realCartierOfFactorial t.fac _)
    (NV.pullsSum a hg z Finset.univ) (realCartierOfFactorial s.fac _) C hv''
  simpa only [neg_one_smul, ← sub_eq_add_neg, hnum.2 C hv', hzero, mul_zero, add_zero]
    using hlin.symm

theorem eventually_small [IsAlgClosed k] (r : Run U) : ∀ᶠ i in atTop, Small (r.w i).f := by
  let c := fun i => (numericalLattice (r.s i).π (r.s i).proj
    (r.s i).pair.1.2.1.1).some
  let d := fun i => (c i).rank
  have hmono : Antitone d := by
    apply antitone_nat_of_succ_le
    intro i
    rcases (r.w i).step with h | h
    · exact rank_small (r.w i) h.1 (c i) (c (i+1))
    · have := h.2
      exact (rank_divisorial (r.w i) (c i) (c (i+1))).le
  obtain ⟨j, hj⟩ := Nat.sInf_mem (Set.range_nonempty d)
  refine eventually_atTop.2 ⟨j, fun i hi => ?_⟩
  rcases (r.w i).step with h | h
  · exact h.1
  · have := h.2
    have hlt : d (i+1) < d j :=
      (rank_divisorial (r.w i) (c i) (c (i+1))).trans_le (hmono hi)
    rw [hj] at hlt
    exact False.elim ((not_lt_of_ge (Nat.sInf_le (s := Set.range d) (Set.mem_range_self (i+1)))) hlt)

end BCHM.Directed
end
end
