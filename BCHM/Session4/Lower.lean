module

public import BCHM.Session4.Perturb
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X U W : Variety k}
  {π : X.S ⟶ U.S} {K B : Divisor X}

omit [IsAlgClosed k] in
theorem primeOfIso (a : Modification W X) (E : Prime W)
    (h : IsoAt a.f (a.f E.val)) : Order.coheight (a.f E.val) = 1 := by
  obtain ⟨V,hV,hiso⟩ := h
  let E₀ : (a.f ⁻¹ᵁ V).toScheme := ⟨E.val,hV⟩
  calc
    _ = Order.coheight ((a.f ∣_ V) E₀) := by
      rw [← morphismRestrict_base_coe a.f V E₀]
      exact coheight_eq_of_isOpenImmersion V.ι
    _ = Order.coheight E₀ := coheight_eq_of_isOpenImmersion (a.f ∣_ V)
    _ = Order.coheight E.val := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι).symm
    _ = 1 := E.property

/-- Resolving the underlying variety away from the dlt open suffices.
Every exceptional divisor of this resolution has strictly positive log
discrepancy for the given pair, hence also for the empty boundary. -/
theorem kltUnderlying {p : ℕ} [CharP k p] (hp : p.Prime)
    (hf : QFactorial X) (h : Dlt K B) : KltPair K 0 := by
  obtain ⟨hlc,V,hs,hpos⟩ := h
  have hx := hlc.2.1.1
  have hk := hlc.2.1.2.1
  letI : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let m : Markings X := ⟨∅, by simp, ∅, by simp, ∅, ∅, by simp⟩
  have hm : m.GoodOn V := by
    refine ⟨fun x hxV => ?_,by simp [m],by simp [m],by simp [m]⟩
    obtain ⟨hr,d,t,hd,ht,_⟩ := hs x hxV
    obtain ⟨A,ha,hxA,_⟩ := exists_isAffineOpen_mem_and_subset hxV
    refine ⟨hr,⟨A,ha⟩,hxA,d,t,∅,hd,ht,?_⟩
    simp [m,Markings.closedUnion,Ideal.map_top]
  obtain ⟨T,a,hi,ht,_,_,_,⟨Z,_,hz,hZ⟩,_⟩ := simultaneousResolution hfrob hx m V hm
  obtain ⟨L,⟨hl,hp'⟩,_⟩ := canonicalLift a hx ht K hk
  obtain ⟨D,hd,_,hd'⟩ := pullbackExists hx ht a K (realCartierOfFactorial hf K)
  obtain ⟨G,hg,_,_⟩ := pullbackExists hx ht a B (realCartierOfFactorial hf B)
  have hsub : SubPair K 0 := ⟨hx,hk,realCartierOfFactorial hf _⟩
  have hzero (E : Prime T) (he : IsoAt a.f (a.f E.val)) : (D-L) E = 0 := by
    let P : Prime X := ⟨a.f E.val,primeOfIso a E he⟩
    rw [Finsupp.sub_apply,hd' P E rfl,hp' P E rfl,sub_self]
  have hsnc (x : T.S) : SNCAt (D-L) x := by
    apply sncAtOfStrictAt ht Z _ _ x (hZ x)
    simp only [support,Set.iUnion_subset_iff]
    intro E hE
    exact closure_minimal (Set.singleton_subset_iff.mpr (hz _ fun he =>
      Finsupp.mem_support_iff.mp hE (hzero E he))) Z.isClosed
  refine ⟨hsub,le_rfl,(kltOnResolution K 0 hsub a ht L (D-L) hl hp'
    (by simpa using hd) hsnc).mpr (fun E => ?_)⟩
  by_cases he : a.f E.val ∈ V
  · rw [hzero E ⟨V,he,hi⟩]
    exact one_pos
  obtain ⟨d,hlog,hge⟩ := hlc.2.2 T ht a E
  have hlt : 0 < d := lt_of_le_of_ne hge fun heq =>
    he (hpos T ht a E (heq.symm ▸ hlog))
  obtain ⟨L',hl',hp'',hd''⟩ := hlog
  have heq := (canonicalLift a hx ht K hk).unique ⟨hl',hp''⟩ ⟨hl,hp'⟩
  subst L'
  have hsum : PullbackCoeff a (K+B) E (D E + G E) := by
    simpa using (hd E).add_smul (hg E) 1
  have hnonneg := (hg E).nonneg hx hlc.1
  rw [Finsupp.sub_apply]
  linarith [hd''.unique hsum hx]

theorem shrinkDlt {p : ℕ} [CharP k p] (hp : p.Prime) (hf : QFactorial X)
    (h : Dlt K B) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) : KltPair K (s • B) := by
  have hk := kltUnderlying hp hf h
  refine ⟨⟨hk.1.1,hk.1.2.1,realCartierOfFactorial hf _⟩,smul_nonneg hs h.1.1,
    fun T ht a => ?_⟩
  obtain ⟨L,hl,hl',hle⟩ := hk.2.2 T ht a
  refine ⟨L,hl,hl',fun E => ?_⟩
  obtain ⟨x,hx,hx'⟩ := hle E
  obtain ⟨d,⟨L',hL',hp',hd⟩,hn⟩ := h.1.2.2 T ht a E
  have heq := (canonicalLift a hk.1.1 ht K hk.1.2.1).unique ⟨hL',hp'⟩ ⟨hl,hl'⟩
  subst L'
  obtain ⟨G,hG,_,_⟩ := pullbackExists hk.1.1 ht a B (realCartierOfFactorial hf B)
  rw [add_zero] at hx
  refine ⟨_,hx.add_smul (hG E) s,?_⟩
  have hm : PullbackCoeff a (K+B) E (x+G E) := by simpa using hx.add_smul (hG E) 1
  have hle' : x + G E ≤ 1 + L E := by linarith [hd.unique hm hk.1.1]
  nlinarith only [mul_le_mul_of_nonneg_left hle' hs, mul_lt_mul_of_pos_left hx' (sub_pos.mpr hs')]

theorem shrinkNegative {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hf : QFactorial X)
    (h : Dlt K B) (ha : Ample π (-(K+B))) :
    ∃ G, KltPair K G ∧ Ample π (-(K+G)) := by
  obtain ⟨ε,hε,hopen⟩ := ampleOpen π hπ h.1.2.1.1 _ B ha (realCartierOfFactorial hf B)
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hε one_pos)
  refine ⟨_,shrinkDlt hp hf h (sub_nonneg.mpr (hs'.trans_le (min_le_right ..)).le)
    (sub_lt_self 1 hs),?_⟩
  rw [sub_smul,one_smul,← add_sub_assoc,neg_sub,sub_eq_add_neg,add_comm]
  exact hopen s (by rw [abs_of_pos hs]; exact hs'.trans_le (min_le_left ..))

end BCHM.Session4
end
end
