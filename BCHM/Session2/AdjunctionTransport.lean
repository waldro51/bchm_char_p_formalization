module
public import BCHM.Session2.AdjunctionCentres
import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Transporting compatible residue frames to a common resolution.
Zero-discrepancy centres on the normalized branch map into every
open containing the ambient zero-discrepancy centres. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction
variable {k : Type u} [Field k] {X Y W T : Variety k} {d : ℕ}
attribute [local instance] Variety.scalars

theorem lcPrincipal [PerfectField k] {K B K' : Divisor X} (h : SubLC K B) (hl : LinEq K' K)
    (U : X.S.Opens) (hz : ContainsZeroCentres K B U) :
    SubLC K' B ∧ ContainsZeroCentres K' B U := by
  obtain ⟨f,hf⟩ := hl
  have hK : IsCanonical K' := by
    simpa only [add_sub_cancel] using h.1.2.1.changeFrame hf
  have hc := Session1.realAdd (Session1.realCartier (principalCartier hf)) h.1.2.2
  rw [← add_assoc,sub_add_cancel] at hc
  suffices ht : ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T)
      (δ : ℝ), LogDiscrepancy a K B E δ → LogDiscrepancy a K' B E δ by
    refine ⟨⟨⟨h.1.1,hK,hc⟩,fun T hn a E => ?_⟩,fun T hn a E hzero => ?_⟩
    · obtain ⟨δ,hd,hδ⟩ := h.2 T hn a E
      exact ⟨δ,ht T hn a E δ hd,hδ⟩
    · obtain ⟨δ,hd,_⟩ := h.2 T hn a E
      obtain ⟨J,hj,hja,hg⟩ := ht T hn a E δ hd
      obtain ⟨M,hm,hma,hm'⟩ := hzero
      have he := (canonicalLift a h.1.1 hn K' hK).unique ⟨hj,hja⟩ ⟨hm,hma⟩
      rw [he] at hg
      have hδ : δ = 0 := by linarith only [hg.unique hm' h.1.1]
      exact hz T hn a E (hδ ▸ hd)
  rintro T ht a E δ ⟨L,hL,hpush,he⟩
  obtain ⟨D,hD,_⟩ := principalExists (a.pull f) ((map_ne_zero a.pull).mpr hf.1)
  have hh : EquationOn (K'-K) ⊤ f := ⟨hf.1,fun Q _ => hf.2 Q⟩
  have hm := he.add_smul (hh.pullCoeff a E (Opens.mem_top _)) 1
  rw [one_smul,one_mul,show K+B+(K'-K) = K'+B by abel] at hm
  refine ⟨L+D,hL.changeFrame hD,?_,?_⟩
  · intro P Q hQ
    rw [Finsupp.add_apply,hpush P Q hQ,hD.2,a.ord_pull h.1.1 ht Q P hQ,← hf.2,
      Finsupp.sub_apply,add_sub_cancel]
  · rw [Finsupp.add_apply,hD.2,show 1 + (L E + (ord E (a.pull f) : ℝ)) - δ =
        1 + L E - δ + (ord E (a.pull f) : ℝ) by abel]
    exact hm

variable [IsAlgClosed k]

theorem liftForm (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (K : Comparison.Frame X d) (t : Fin d → X.F) (u : X.F) (h : K.ω = u • wedge X t) :
    ∃ L : Comparison.Frame W d, PushesTo a L.K K.K ∧
      L.ω = a.pull u • wedge W (a.pull ∘ t) := by
  obtain ⟨hd,ν,hν,hform,hcomp⟩ := a.liftFrame hx hw K.dim K.ω K.nz
  obtain ⟨A,hA⟩ := canonicalFromFrame hw hd ν hν
  refine ⟨⟨hd,ν,hν,A,hA⟩,?_,?_⟩
  · intro P F he
    obtain ⟨m,hm,hs⟩ := hA F
    obtain ⟨z,hz,hz'⟩ := K.coeff P
    change IsLeast (frameOrders P K.ω) (-z) at hz'
    rw [hcomp F P he] at hs
    change A F = K.K P
    rw [hm,hz,neg_inj.mp (hs.unique hz')]
  · have hu : u ≠ 0 := fun he => K.nz (by rw [h,he,zero_smul])
    have hf : wedge X t = u⁻¹ • K.ω := by rw [h,inv_smul_smul₀ hu]
    have hw' : wedge W (a.pull ∘ t) = a.pull u⁻¹ • ν := hform t _ hf
    change ν = a.pull u • wedge W (a.pull ∘ t)
    rw [hw',map_inv₀,smul_inv_smul₀ ((map_ne_zero a.pull).mpr hu)]


theorem residueStrict
    (f : Y.S ⟶ X.S) (ho : f ≫ X.toSpec = Y.toSpec)
    (hf : Function.Surjective (f.stalkMap (genericPoint Y.S))) (P : Prime X)
    (hp : f (genericPoint Y.S) = P.val) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (E : Prime Y) (K : Comparison.Frame X (d+1)) (L : Comparison.Frame Y d)
    (e u : X.F) (v : Y.F) (t : Fin d → X.F) (s : Fin d → Y.F)
    (he : ord P e = 1) (hu : RestrictsFunction f u v) (hv : v ≠ 0)
    (ht : ∀ i, RestrictsFunction f (t i) (s i))
    (hK : K.ω = (u/e) • wedge X (Fin.cons e t)) (hL : L.ω = v • wedge Y s)
    (B : Divisor X) (hP : B P = 1) (hB : ∀ Q, B Q ≤ 1)
    (R : Prime X) (hR : B R < 1) (hr : f E.val ∈ R.locus)
    (hs : SNCAt (B+(1-B R) • R.divisor) (f E.val))
    {r : ℕ} (c : Fin r → ℝ) (a : Fin r → X.F) (b : Fin r → Y.F)
    (ha : ∀ i, a i ≠ 0 ∧ RestrictsFunction f (a i) (b i) ∧ b i ≠ 0)
    (h : ∀ Q : Prime X, Q.val ⤳ f E.val → (K.K+B) Q = ∑ i, c i * (ord Q (a i) : ℝ)) :
    (∑ i, c i * (ord E (b i) : ℝ)) < 1 + L.K E := by
  let D := B+(1-B R) • R.divisor
  have h1 : D R = 1 := by simp [D,Prime.divisor]
  have hRP : R ≠ P := fun he => hR.ne (he ▸ hP)
  have hP' : D P = 1 := by simp [D,hP,Prime.divisor,hRP]
  have hb (Q) : D Q ≤ 1 := by
    by_cases hq : R = Q
    · subst Q; exact h1.le
    · simpa [D,Prime.divisor,hq] using hB Q
  have hsnc := hs
  obtain ⟨_,_,w,_,hw,j,_,hj⟩ := hs
  let A : {Q : Prime X // D Q ≠ 0 ∧ f E.val ∈ Q.locus} := ⟨R,h1.trans_ne one_ne_zero,hr⟩
  let z := w (j A)
  let l := Graphs.germ X (f E.val) z
  let l' := Graphs.germ Y E.val (f.stalkMap E.val z)
  have hll : RestrictsFunction f l l' := Session1.restrict_germ f E.val z
  obtain ⟨V,hV,hl,hV'⟩ := hj A
  have hloc (Q : Prime X) (hQ : Q.val ⤳ f E.val) :
      R.divisor Q = (ord Q l : ℝ) := hV' Q (hQ.mem_open V.isOpen hV)
  have hps : P.val ⤳ f E.val := hp ▸ (genericPoint_specializes E.val).map f.continuous
  have hl0 : ord P l = 0 := by
    have := hloc P hps
    simpa [Prime.divisor,hRP] using this.symm
  have hl' : l' ≠ 0 := by
    intro hz
    have := (Comparison.restrictZeroAt hx f hp (show l ≠ 0 from hl)).mp (show RestrictsFunction f l 0 by rwa [← hz])
    change 1 ≤ ord P l at this
    omega
  have hpos : 0 < (ord E l' : ℝ) := by
    have := primeStalkDVR hy E
    have hn : f.stalkMap E.val z ≠ 0 := fun hz => hl' (by simp [l',Graphs.germ,hz])
    have hu' : z ∈ IsLocalRing.maximalIdeal _ := by
      rw [← hw]; exact Ideal.subset_span (Set.mem_range_self _)
    exact_mod_cast (show 0 < ord E l' from (Scheme.mem_maximalIdeal_iff_one_le_ord hn).mp
      (fun h => hu' ((isUnit_map_iff (f.stalkMap E.val).hom z).mp h)))
  have hres := residueBound f ho hf P hp hx hy E K L e u v t s he hu hv ht hK hL
    D hP' hb hsnc (Fin.cons (1-B R) c) (Fin.cons l a) (Fin.cons l' b)
    (by
      intro i
      cases i using Fin.cases with
      | zero => simpa using (show l ≠ 0 ∧ RestrictsFunction f l l' ∧ l' ≠ 0 from ⟨hl,hll,hl'⟩)
      | succ i => simpa using ha i)
    (by
      intro Q hQ
      rw [show K.K+D = (K.K+B)+(1-B R) • R.divisor by exact (add_assoc _ _ _).symm]
      rw [Finsupp.add_apply,h Q hQ,Finsupp.smul_apply,smul_eq_mul,hloc Q hQ,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,add_comm])
  rw [Fin.sum_univ_succ] at hres
  simp only [Fin.cons_zero,Fin.cons_succ] at hres
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (mul_pos (sub_pos.mpr hR) hpos)) hres

private theorem enoughOnLift (S : Prop) (hy : IsNormal Y.S) (ht : IsNormal T.S) (b : Modification T Y)
    (E : Prime T) (L G : Divisor Y) (hL : IsCanonical L) (hG : RCartier (L+G))
    (h : ∃ (V : Variety k) (a : Modification V T) (F : Prime V) (M : Divisor V) (v : ℝ),
      IsNormal V.S ∧ a.f F.val = E.val ∧ IsCanonical M ∧
      PushesTo (Resolution.compose b a) M L ∧ PullbackCoeff (Resolution.compose b a) (L+G) F v ∧
      v ≤ 1 + M F ∧ (¬S → v < 1 + M F)) :
    ∃ δ, LogDiscrepancy b L G E δ ∧ 0 ≤ δ ∧ (¬S → 0 < δ) := by
  obtain ⟨V,a,F,M,v,hv,hF,hM,hML,hg,hv',hs⟩ := h
  let c := Resolution.compose b a
  obtain ⟨N,⟨hn,hnb⟩,_⟩ := canonicalLift b hy ht L hL
  obtain ⟨J,⟨hj,hja⟩,_⟩ := canonicalLift a ht hv N hn
  have he : M = J := (canonicalLift c hy hv L hL).unique ⟨hM,hML⟩
    ⟨hj,PushesTo.compose (a := b) (b := a) (c := c) rfl hy ht hnb hja⟩
  obtain ⟨D,hp,hd,_⟩ := pullbackExists hy ht b (L+G) hG
  obtain ⟨H,hq,_,hpush⟩ := pullbackExists ht hv a D hd
  have heq := ((pullCoeffComposite (c := c) (b := a) rfl hy ht hG hp F v).mpr hg).unique (hq F) ht
  rw [heq,hpush E F hF,he,hja E F hF] at hv' hs
  exact ⟨1 + N E - D E,⟨N,hn,hnb,by rw [sub_sub_cancel]; exact hp E⟩,sub_nonneg.mpr hv',
    fun hn => sub_pos.mpr (hs hn)⟩

set_option maxHeartbeats 1000000 in
theorem branchSubLc {p : ℕ} [CharP k p] (hp : p.Prime)
    (f : Y.S ⟶ X.S) (ho : f ≫ X.toSpec = Y.toSpec)
    (hf : Function.Surjective (f.stalkMap (genericPoint Y.S))) (P : Prime X)
    (hpf : f (genericPoint Y.S) = P.val) (hy : IsNormal Y.S)
    (K : Comparison.Frame X (d+1)) (L : Comparison.Frame Y d)
    (e u : X.F) (v : Y.F) (t : Fin d → X.F) (s : Fin d → Y.F)
    (he : ord P e = 1) (hu : RestrictsFunction f u v) (hv : v ≠ 0)
    (ht : ∀ i, RestrictsFunction f (t i) (s i))
    (hK : K.ω = (u/e) • wedge X (Fin.cons e t)) (hL : L.ω = v • wedge Y s)
    (B : Divisor X) (G : Divisor Y) (hP : B P = 1) (hc : SubLC K.K B)
    (U : X.S.Opens) (hU : genericPoint X.S ∈ U) (hcent : ContainsZeroCentres K.K B U)
    {r : ℕ} (c : Fin r → ℝ) (A : Fin r → Divisor X) (H : Fin r → Divisor Y)
    (hA : K.K + B = ∑ i, c i • A i) (hH : L.K + G = ∑ i, c i • H i)
    (h : ∀ (y : Y.S) (i : Fin r), ∃ (t : X.F) (s : Y.F),
      LocalEquation (A i) (f y) t ∧ RestrictsFunction f t s ∧ LocalEquation (H i) y s) :
    SubLC L.K G ∧ ContainsZeroCentres L.K G (f ⁻¹ᵁ U) := by
  have hcar : RCartier (L.K+G) := by
    refine ⟨r,c,H,fun i => Session1.cartier_of_frames (fun y => ?_),hH⟩
    obtain ⟨_,b,_,_,hb⟩ := h y i
    exact ⟨b,hb⟩
  have hcan : IsCanonical L.K := ⟨d,L.dim,L.ω,L.nz,L.coeff⟩
  suffices hbound : ∀ (T : Variety k), IsNormal T.S → ∀ (b : Modification T Y) (E : Prime T),
      ∃ δ, LogDiscrepancy b L.K G E δ ∧ 0 ≤ δ ∧ (f (b.f E.val) ∉ U → 0 < δ) by
    refine ⟨⟨⟨hy,hcan,hcar⟩,fun T hT b E => ?_⟩,fun T hT b E hd => ?_⟩
    · obtain ⟨δ,hδ,hge,_⟩ := hbound T hT b E
      exact ⟨δ,hδ,hge⟩
    · obtain ⟨δ,⟨M,hm,hmb,hg⟩,_,hp⟩ := hbound T hT b E
      obtain ⟨J,hj,hjb,hj'⟩ := hd
      have he := (canonicalLift b hy hT L.K hcan).unique ⟨hm,hmb⟩ ⟨hj,hjb⟩
      rw [he] at hg
      by_contra hn
      have hpos := hp hn
      linarith only [hpos,hg.unique hj' hy]
  intro T hT b E
  apply enoughOnLift (f (b.f E.val) ∈ U) hy hT b E L.K G hcan hcar
  have hx := hc.1.1
  obtain ⟨W,a,M,C,hMC,hlc,hpush,hpull,hs,hl⟩ := resolveCentres hp hc U hU hcent
  obtain ⟨V,g,j,hV,hsq⟩ := liftToAmbient a hx (b.f ≫ f) P
    (by rw [Scheme.Hom.comp_apply,mapGeneric,hpf])
  let q := Resolution.compose b g
  have hsq' : j ≫ a.f = q.f ≫ f := by rw [hsq]; change _ = (g.f ≫ b.f) ≫ f; rw [Category.assoc]
  obtain ⟨F,hF,_⟩ := g.primeOver hT E
  obtain ⟨Q,hQ,hjQ⟩ := strictImage a hx j P (by
    change (j ≫ a.f) (genericPoint V.S) = P.val
    rw [hsq',Scheme.Hom.comp_apply,mapGeneric,hpf])
  have hjo : j ≫ W.toSpec = V.toSpec := by
    rw [← a.projective.2,← Category.assoc,hsq',Category.assoc,ho,q.projective.2]
  have hj : Function.Surjective (j.stalkMap (genericPoint V.S)) := by
    have hf' := genericSurjective q hf
    rw [← hsq',Scheme.Hom.stalkMap_comp] at hf'
    intro y
    obtain ⟨x,hx'⟩ := hf' y
    exact ⟨a.f.stalkMap (j (genericPoint V.S)) x,hx'⟩
  have hw := hMC.1
  have hCQ : C Q = 1 := by
    have heq := hpull.pushesTo hx hw P Q hQ
    rw [Finsupp.add_apply,hpush P Q hQ,Finsupp.add_apply,hP] at heq
    exact add_left_cancel heq
  obtain ⟨K',hK',hform⟩ := liftForm a hx hw K (Fin.cons e t) (u/e) hK
  obtain ⟨L',hL',hres⟩ := liftForm q hy hV L s v hL
  have hKM : M = K'.K := (canonicalLift a hx hw K.K hc.1.2.1).unique ⟨hMC.2.1,hpush⟩
    ⟨⟨_,K'.dim,K'.ω,K'.nz,K'.coeff⟩,hK'⟩
  rw [hKM,hA] at hpull
  obtain ⟨w,w',hw',hE,hcoeff⟩ := pullSquare q a hx hsq' F c A H h hpull
  rw [← hH] at hcoeff
  refine ⟨V,g,F,L'.K,_,hV,hF,⟨_,L'.dim,L'.ω,L'.nz,L'.coeff⟩,hL',hcoeff,?_⟩
  rw [map_div₀,show a.pull ∘ (Fin.cons (α := fun _ => X.F) e t) =
      Fin.cons (α := fun _ => W.F) (a.pull e) (a.pull ∘ t) by
        funext i; cases i using Fin.cases <;> simp] at hform
  constructor
  · exact residueBound j hjo hj Q hjQ hw hV F K' L' (a.pull e) (a.pull u) (q.pull v)
      (a.pull ∘ t) (q.pull ∘ s) ((a.ord_pull hx hw Q P hQ e).trans he)
      (restrictionSquare q a hsq' hu) ((map_ne_zero q.pull).mpr hv)
      (fun i => restrictionSquare q a hsq' (ht i)) hform hres C hCQ hlc.bound
      (hs _) c w w' hw' hE
  intro hbad
  obtain ⟨R,hR,hr,hs'⟩ := hl (j F.val) (by
    rw [← Scheme.Hom.comp_apply,hsq,Scheme.Hom.comp_apply,hF]
    exact hbad)
  exact residueStrict j hjo hj Q hjQ hw hV F K' L' (a.pull e) (a.pull u) (q.pull v)
    (a.pull ∘ t) (q.pull ∘ s) ((a.ord_pull hx hw Q P hQ e).trans he)
    (restrictionSquare q a hsq' hu) ((map_ne_zero q.pull).mpr hv)
    (fun i => restrictionSquare q a hsq' (ht i)) hform hres C hCQ hlc.bound
    R hR hr hs' c w w' hw' hE

end BCHM.Adjunction
end
