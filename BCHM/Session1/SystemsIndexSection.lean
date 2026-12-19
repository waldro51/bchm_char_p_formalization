module

public import BCHM.Session1.SystemsIndexAdjoint
import BCHM.Session1.BoundedGeneration
import BCHM.Session1.BoundedPairing
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsOrders
import BCHM.Session1.FrameRelations
import BCHM.Session1.ChartClearing
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
First choose an arbitrary twist on the common graph generating at
the generic point over a prime downstairs. This needs no bound on the
twist. It is absorbed into the Frobenius powers below.
-/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Bounded.Index
open Session1
variable {k : Type u} [Field k] {T W : Variety k} {b : Modification T W}
    {H : Divisor W} {D J : Divisor T} {E : Prime W} {P : Prime T}
    {n : ℕ} {s : Fin n → W.F}

private theorem prime_open (hw : IsNormal W.S) (hp : b.f P.val = E.val)
    (U : T.S.Opens) (hu : P.val ∈ U) :
    ∃ V : W.S.Opens, E.val ∈ V ∧ b.f ⁻¹ᵁ V ≤ U := by
  have := isProper_of_isProjectiveMorphism _ b.projective.1
  let V : W.S.Opens := ⟨(b.f '' (U : Set T.S)ᶜ)ᶜ,
    (b.f.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨V,?_,fun x hx => by_contra fun hx' => hx ⟨x,hx',rfl⟩⟩
  rintro ⟨z,hz,hz'⟩
  obtain ⟨A,hA,hi⟩ := b.isoAtPrime hw E
  let x : b.f ⁻¹ᵁ A := ⟨z,show b.f z ∈ A by rwa [hz']⟩
  let y : b.f ⁻¹ᵁ A := ⟨P.val,show b.f P.val ∈ A by rwa [hp]⟩
  have he : x = y := by
    apply (b.f ∣_ A).isOpenEmbedding.injective
    exact Subtype.ext ((morphismRestrict_base_coe b.f A x).trans
      ((hz'.trans hp.symm).trans (morphismRestrict_base_coe b.f A y).symm))
  have : z = P.val := congrArg Subtype.val he
  exact hz (this.symm ▸ hu)

private theorem pull_boundary (hw : IsNormal W.S) (ht : IsNormal T.S)
    (hc : Cartier H) (hj : PullsTo b H J) {u : W.F} (hu : u ≠ 0)
    (hs : u ∈ complete H 1) (P : Prime T) (hn : ¬ GeneratesAt H 1 u (b.f P.val)) :
    0 < (ord P (b.pull u) : ℝ) + J P := by
  have := primeStalkDVR ht P
  obtain ⟨V,f,hV,hf⟩ := hc (b.f P.val)
  have he : LocalEquation H (b.f P.val) f := ⟨V,hV,hf⟩
  obtain ⟨z,hz⟩ := Pairing.section_germ hw he hs
  have hz' : ¬ IsUnit z := fun h => hn (Pairing.unit_generates he z h hz)
  let y := b.f.stalkMap P.val z
  have hy : ¬ IsUnit y := fun h => hz' (isUnit_of_map_unit (b.f.stalkMap P.val).hom _ h)
  have hy' : algebraMap _ T.S.functionField y = b.pull f * b.pull u := by
    dsimp [y]
    rw [b.pull_stalk,hz,map_mul]
  have hf' := (map_ne_zero_iff b.pull b.pull.injective).mpr hf.1
  have hu' := (map_ne_zero_iff b.pull b.pull.injective).mpr hu
  have hy0 : y ≠ 0 := fun h => mul_ne_zero hf' hu' (by rw [← hy',h,map_zero])
  have ho := (Scheme.mem_maximalIdeal_iff_one_le_ord (X := T.S) (x := P.val) hy0).mp hy
  rw [hy',Scheme.ord_mul hf' hu'] at ho
  rw [(hj P).unique ((show EquationOn H V f from hf).pullCoeff b P hV) hw,add_comm]
  unfold ord
  exact_mod_cast (show (0:ℤ) < Scheme.ord (b.pull f) P.val + Scheme.ord (b.pull u) P.val by omega)


theorem initial_section (hw : IsNormal W.S) (ht : IsNormal T.S)
    (hp : b.f P.val = E.val) (he : Embedding H s) (hj : PullsTo b H J)
    (hd : Cartier D) :
    ∃ (m : ℕ) (w : T.F), w ∈ complete (D+m • J) 1 ∧
      GeneratesAt (D+m • J) 1 w P.val := by
  obtain ⟨U,f,hU,hf,hf'⟩ := hd P.val
  obtain ⟨V,hV,hvu⟩ := prime_open hw hp U hU
  obtain ⟨i,hi⟩ := he.2.2.1 E.val
  obtain ⟨A,_,ha,hg,_⟩ := he.2.2.2 i
  obtain ⟨q,hq,hq'⟩ := ha.exists_basicOpen_le (V := V) ⟨E.val,hV⟩ ((hg _).mpr hi)
  let q' := b.f.app A q
  have heq : T.S.basicOpen q' = b.f ⁻¹ᵁ W.S.basicOpen q :=
    (b.f.preimage_basicOpen q).symm
  have hqu : T.S.basicOpen q' ≤ U := by
    rw [heq]
    exact le_trans (show b.f ⁻¹ᵁ W.S.basicOpen q ≤ b.f ⁻¹ᵁ V from fun _ h => hq h) hvu
  have hp' : P.val ∈ T.S.basicOpen q' := by rw [heq, Scheme.Hom.mem_preimage,hp]; exact hq'
  obtain ⟨g,hg0,hgz,hgp⟩ := basic_boundary ht q' P.val hp'
  obtain ⟨m,hm⟩ := clear_poles (V := T.S.basicOpen q') (W := b.f ⁻¹ᵁ A) D 0 f⁻¹ g
    (inv_ne_zero hf) hg0 (fun Q h => by simp [ord,hf' Q (hqu h)])
    (fun Q h => by simp [hgz Q h]) (fun Q h h' => by
      rw [Finsupp.zero_apply,add_zero];exact_mod_cast hgp Q h h')
  have hs := (he.2.1 i).1
  have ht0 := (map_ne_zero_iff b.pull b.pull.injective).mpr hs
  have hfg := mul_ne_zero (inv_ne_zero hf) (pow_ne_zero m hg0)
  have hzero (Q : Prime T) (hQ : Q.val ∈ b.f ⁻¹ᵁ A) : (ord Q (b.pull (s i)):ℝ)+J Q = 0 := by
    obtain ⟨_,B,hB,hB'⟩ := (hg _).mp hQ
    have ht' : EquationOn H B (s i)⁻¹ := by
      refine ⟨inv_ne_zero hs,fun R hR => ?_⟩
      have h := hB' R hR
      rw [Nat.cast_one,one_mul] at h
      rw [ord,Scheme.ord_inv,Int.cast_neg]
      exact eq_neg_of_add_eq_zero_right h
    rw [(hj Q).unique (ht'.pullCoeff b Q hB) hw,map_inv₀]
    simp [ord]
  obtain ⟨l,hl⟩ := clear_poles (V := b.f ⁻¹ᵁ A) (W := ⊤) D J _ _ hfg ht0
    (by simpa only [smul_zero,add_zero] using hm) hzero
    (fun Q _ hQ => pull_boundary hw ht he.1 hj hs (he.2.1 i).2 Q (mt (hg _).mpr hQ))
  have hne := mul_ne_zero hfg (pow_ne_zero l ht0)
  refine ⟨l,_,(unroundedSectionTest _ _ _ _ hne).mpr (by simpa using hl),hne,T.S.basicOpen q',
    hp',fun Q hQ => ?_⟩
  have h := hzero Q (T.S.basicOpen_le q' hQ)
  have hg' : Scheme.ord g Q.val = 0 := hgz Q hQ
  unfold ord at *
  rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul,
    Scheme.ord_mul hfg (pow_ne_zero l ht0),Scheme.ord_mul (inv_ne_zero hf) (pow_ne_zero m hg0),
    Scheme.ord_inv,Scheme.ord_pow,Scheme.ord_pow,hg',hf' Q (hqu hQ)]
  push_cast
  rw [eq_neg_of_add_eq_zero_right h]
  ring

private theorem pull_member (hw : IsNormal W.S) (ht : IsNormal T.S)
    (hc : RCartier H) (hj : PullsTo b H J) {u : W.F} (hs : u ∈ complete H 1) :
    b.pull u ∈ complete J 1 := by
  by_cases hu : u = 0
  · exact Or.inl (by rw [hu,map_zero])
  have hu' := (map_ne_zero_iff b.pull b.pull.injective).mpr hu
  obtain ⟨U,hU,_⟩ := principalExists u hu
  have hnon : 0 ≤ H+U := by
    intro Q
    have h := (unroundedSectionTest _ _ _ _ hu).mp hs Q trivial
    simpa [hU.2,add_comm] using h
  apply (unroundedSectionTest _ _ _ _ hu').mpr
  intro Q _
  rw [Nat.cast_one,one_mul,add_comm]
  exact coeffNonneg hw ht (realAdd hc (realCartier (D := U) (fun _ => ⟨⊤,u,trivial,hu,fun Q _ => hU.2 Q⟩))) hnon
    (coeffAdd (hj Q) (coeffPrincipal hU))

set_option maxHeartbeats 750000 in
theorem lift_generation (hw : IsNormal W.S) (ht : IsNormal T.S)
    (hp : b.f P.val = E.val) (hc : Cartier H) (hj : PullsTo b H J)
    {g : T.F} (hg : g ∈ complete D 1) (hg' : GeneratesAt D 1 g P.val)
    {q : ℕ} (h : GeneratesPowers H q E.val) : GeneratesPowers (D+J) q P.val := by
  have := primeStalkDVR ht P
  intro t ht' u
  let R := T.S.presheaf.stalk P.val
  let S := W.S.presheaf.stalk E.val
  let a := algebraMap R T.S.functionField
  let c := algebraMap S W.S.functionField
  obtain ⟨V,v,hV,hv⟩ := hc E.val
  have hv' : LocalEquation H E.val v := ⟨V,hV,hv⟩
  have hv0 := (map_ne_zero_iff b.pull b.pull.injective).mpr hv.1
  obtain ⟨A,hA,ht0,he⟩ := ht'
  obtain ⟨hg0,B,hB,hg''⟩ := hg'
  have ht1 : t*g ≠ 0 := mul_ne_zero ht0 hg0
  have hr : b.pull v/(t*g) ∈ Set.range a := by
    have hv1 := hj.pushesTo hw ht E P hp
    have he' := he P hA
    have hg1 := hg'' P hB
    rw [Finsupp.add_apply,hv1,hv.2 E hV] at he'
    rw [Nat.cast_one,one_mul] at hg1
    unfold ord at *
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg (X := T.S) (x := P.val) _).mpr
    rw [Scheme.ord_div _ hv0 ht1,Scheme.ord_mul ht0 hg0,show Scheme.ord (b.pull v) P.val = Scheme.ord v E.val from b.ord_pull hw ht P E hp v]
    exact_mod_cast (show (0:ℝ) ≤ Scheme.ord v E.val -
      ((Scheme.ord t P.val:ℝ)+Scheme.ord g P.val) by linarith only [he',hg1])
  obtain ⟨r,hr⟩ := hr
  obtain ⟨w,hw'⟩ := b.pull.surjective (a (r*u))
  obtain ⟨v',hv''⟩ := (b.pull_regular_iff hw P E hp w).mp ⟨_,hw'.symm⟩
  obtain ⟨m,l,z,hz,hl⟩ := h v hv' v'
  have hh (i : Fin m) : b.pull (c (l i)) ∈ Set.range a :=
    (b.pull_regular_iff hw P E hp _).mpr ⟨_,rfl⟩
  choose L hL using hh
  have hc' := qCartierReal (show QCartier H from ⟨1,by decide,by simpa using hc⟩)
  refine ⟨m,L,fun i => g*b.pull (z i),fun i =>
    GrowthBound.multiply hg (pull_member hw ht hc' hj (hz i)),?_⟩
  have hw'' : a u = (t*g/b.pull v)*b.pull (c v') := by
    change c v' = w at hv''
    rw [hv'',hw',map_mul,hr,← mul_assoc,div_mul_div_cancel₀ hv0,div_self ht1,one_mul]
  change a u = ∑ i, a (L i)^q * _
  change c v' = ∑ i, c (l i)^q * _ at hl
  rw [hw'',hl,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,map_pow,map_mul,hL]
  field_simp


variable [IsAlgClosed k] {p d : ℕ} [CharP k p] {S : Divisor T}

theorem graph_log_section (hp : p.Prime) (hw : IsNormal W.S) (ht : Graphs.Regular T)
    (hd : topologicalKrullDim W.S = d) (hk : IsCanonical S)
    (hs : Embedding H s) (hh : AbsoluteAmple H)
    (hc : Cartier J) (hj : PullsTo b H J) (he : b.f P.val = E.val) :
    ∃ z ∈ complete (S+P.divisor+(d+1) • J) 1,
      GeneratesAt (S+P.divisor+(d+1) • J) 1 z P.val := by
  have hd' : Cartier (S + P.divisor) := cartier_add
    (ht.integralCartier _ (integralCanonical hk)) (ht.integralCartier _ (integralPrime _))
  obtain ⟨m,g,hg,hg'⟩ := initial_section hw ht.normal he hs hj hd'
  apply generate_of_powers hp ht hk (Generation.cartier_nat hc _) (.inr ⟨P,rfl,rfl⟩)
  have hm := cartier_neg (Generation.cartier_nat hs.1 m)
  filter_upwards [asymptotic_generation hp hw hd hs hh hm] with e h
  have hJ : PullsTo b (-(m • H) + p^e • ((d+1) • H)) (-(m • J) + p^e • ((d+1) • J)) := by
    intro Q
    simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.neg_apply,nsmul_eq_mul]
    simp only [← Nat.cast_smul_eq_nsmul ℝ]
    apply coeffAdd
    · simpa using coeffSmul (coeffSmul (hj Q) (m:ℝ)) (-1)
    · exact coeffSmul (coeffSmul (hj Q) ((d+1:ℕ):ℝ)) ((p^e:ℕ):ℝ)
  have hc' := cartier_add hm (Generation.cartier_nat (Generation.cartier_nat hs.1 (d+1)) (p^e))
  have h' := lift_generation hw ht.normal he hc' hJ hg hg' (h E.val)
  rw [show S+P.divisor+m • J + (-(m • J) + p^e • ((d+1) • J)) =
    S+P.divisor+p^e • ((d+1) • J) by abel] at h'
  exact h'

end BCHM.Bounded.Index
end
