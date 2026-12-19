module

public import BCHM.Cone
public import BCHM.Session1.Linear
public import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring

/-! Primewise generation and numerical pullback on a common birational
model. The section test at a single prime is the same support calculation
as in BoundedAmple, before introducing the intersection theory imports. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X W U : Variety k}
  {π : X.S ⟶ U.S} {φ : BirationalContraction π}

private theorem generate_prime {P : Prime X} {m : ℕ} {H : Divisor X} {s : X.F}
    (hs : s ≠ 0) (he : (ord P s : ℝ) + m*H P = 0) : GeneratesAt H m s P.val := by
  obtain ⟨D,hD,_⟩ := principalExists s hs
  let Z := support (D + m • H)
  have hZ : IsClosed Z := isClosed_biUnion_finset fun _ _ => isClosed_closure
  refine ⟨hs, ⟨Zᶜ,hZ.isOpen_compl⟩, ?_, fun Q hQ => ?_⟩
  · change P.val ∉ Z
    intro h
    obtain ⟨Q,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hQ,hPQ⟩ := Set.mem_iUnion.mp h
    have hle : P.val ≤ Q.val := specializes_iff_mem_closure.mpr hPQ
    have heq : P = Q := by
      apply Subtype.ext
      by_contra hn
      have hlt : P.val < Q.val :=
        lt_iff_le_not_ge.mpr ⟨hle, fun h => hn (Specializes.antisymm h hle).eq⟩
      have hc := Order.coheight_add_one_le hlt
      rw [P.property,Q.property] at hc
      norm_num at hc
    subst Q
    exact (Finsupp.mem_support_iff.mp hQ)
      (by simpa only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hD.2] using he)
  · by_contra h
    have hm : Q ∈ (D + m • H).support := Finsupp.mem_support_iff.mpr
      (by simpa only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,hD.2] using h)
    exact (show Q.val ∉ Z from hQ)
      (Set.mem_iUnion.mpr ⟨Q,Set.mem_iUnion.mpr ⟨hm,subset_closure (Set.mem_singleton Q.val)⟩⟩)


private theorem cartier_multiple {H : Divisor X} (hc : Cartier H) (m : ℕ) :
    Cartier (m • H) := by
  induction m with
  | zero => rw [zero_smul]; exact (restrict_zero (𝟙 X.S)).1
  | succ n ih => rw [succ_nsmul]; exact cartier_add ih hc

private theorem power_at_prime (D : Divisor X) {P : Prime X} {s : X.F}
    {V : X.S.Opens} {m : ℕ} (ht : IsSection D V m s) (hs : s ≠ 0)
    (hP : (ord P s : ℝ) + m*D P = 0) (n : ℕ) :
    IsSection D V (m*n) (s^n) ∧ GeneratesAt D (m*n) (s^n) P.val := by
  have ho (Q : Prime X) : (ord Q (s^n) : ℝ) + ↑(m*n) * D Q =
      (n : ℝ) * ((ord Q s : ℝ) + (m : ℝ)* D Q) := by
    rw [ord,ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    ring
  refine ⟨(unroundedSectionTest _ _ _ _ (pow_ne_zero n hs)).mpr (fun Q hQ => ?_),
    generate_prime (pow_ne_zero n hs) (by rw [ho,hP,mul_zero])⟩
  rw [ho]
  exact mul_nonneg (Nat.cast_nonneg n) ((unroundedSectionTest _ _ _ _ hs).mp ht Q hQ)

def FreeAtPrimes (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ Cartier (m • D) ∧
    ∀ P : Prime X, ∃ V : U.S.affineOpens, π P.val ∈ V.1 ∧
      ∃ t, IsSection D (π ⁻¹ᵁ V.1) m t ∧ GeneratesAt D m t P.val

theorem ample_free_at_primes {H : Divisor X} (ha : AmpleCartier π H) :
    FreeAtPrimes π H := by
  have hv (x : X.S) : ∃ V : U.S.affineOpens, π x ∈ V.1 := by
    obtain ⟨V,hV,h,_⟩ := exists_isAffineOpen_mem_and_subset
      (show π x ∈ (⊤ : U.S.Opens) from trivial)
    exact ⟨⟨V,hV⟩,h⟩
  choose V hV using hv
  choose m s A hm hs hx _ he using fun x => ha.2 (V x) x (hV x)
  have := X.compact
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover (fun x => (A x : Set X.S))
    (fun x => (A x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  refine ⟨∏ x ∈ S, m x, Finset.prod_pos (fun x _ => hm x),
    cartier_multiple ha.1 _,fun P => ?_⟩
  obtain ⟨x,hxS,hPx⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ P.val))
  obtain ⟨hV',hs',W,hw,hW⟩ := (he x P.val).mp hPx
  obtain ⟨n,hn⟩ := Finset.dvd_prod_of_mem m hxS
  exact ⟨V x,hV',s x ^ n,by rw [hn]; exact power_at_prime H (hs x) hs' (hW P hw) n⟩

theorem free_at_primes_transform (hx : IsNormal X.S) (hf : QFactorial φ.Y)
    {D : Divisor X} {G : Divisor φ.Y} (h : TransformsTo φ D G)
    (hm : FreeAtPrimes π D) : FreeAtPrimes φ.ρ G := by
  obtain ⟨m,hm,hc,hg⟩ := hm
  have lift (Q : Prime φ.Y) : ∃ E : Prime φ.W, ∃ P : Prime X,
      φ.a.f E.val = P.val ∧ φ.b.f E.val = Q.val := by
    obtain ⟨E,he,_⟩ := φ.b.primeOver φ.normal Q
    exact ⟨E,⟨_,φ.noExtraction E (by rw [he,Q.property])⟩,rfl,he⟩
  have hq : QCartier (m • G) := by
    apply hf
    intro Q
    obtain ⟨E,P,ha,hb⟩ := lift Q
    rw [Finsupp.smul_apply,h E P Q ha hb,← Finsupp.smul_apply]
    exact coeff_integer hc P
  obtain ⟨n,hn,hc'⟩ := hq
  refine ⟨m*n,Nat.mul_pos hm hn,by rw [mul_comm,mul_smul]; exact hc',fun Q => ?_⟩
  obtain ⟨E,P,ha,hb⟩ := lift Q
  obtain ⟨V,hV,t,ht,ht0,W,hW,hord⟩ := hg P
  let u := φ.b.pull.symm (φ.a.pull t)
  have hu : u ≠ 0 := by simp [u,ht0]
  have hv (R : Prime φ.Y) (F : Prime φ.W) (L : Prime X)
      (hF : φ.a.f F.val = L.val) (hR : φ.b.f F.val = R.val) :
      φ.ρ R.val = π L.val ∧
      (ord R u : ℝ) + m * G R = (ord L t : ℝ) + m * D L := by
    constructor
    · rw [← hR,← hF,← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,φ.overBase]
    rw [h F L R hF hR,← φ.b.ord_pull φ.normal φ.normalW F R hR,
      ← φ.a.ord_pull hx φ.normalW F L hF,show φ.b.pull u = φ.a.pull t from
        φ.b.pull.apply_symm_apply _]
  have hsec : IsSection G (φ.ρ ⁻¹ᵁ V.1) m u := by
    apply (unroundedSectionTest _ _ _ _ hu).mpr
    intro R hR
    obtain ⟨F,L,hF,hL⟩ := lift R
    obtain ⟨e,e'⟩ := hv R F L hF hL
    change φ.ρ R.val ∈ V.1 at hR
    rw [e] at hR
    rw [e']
    exact (unroundedSectionTest _ _ _ _ ht0).mp ht L hR
  obtain ⟨eq,eq'⟩ := hv Q E P ha hb
  exact ⟨V,by rwa [eq],u^n,power_at_prime G hsec hu (eq'.trans (hord P hW)) n⟩

private theorem restriction_modification (a : Modification W X) (f : X.F) :
    RestrictsFunction a.f f (a.pull f) := by
  have he : a.f (genericPoint W.S) = genericPoint X.S := by
    have h := a.birational
    rw [isBirational_iff,genericPoints_eq_singleton,genericPoints_eq_singleton,Set.bijOn_singleton] at h
    exact h.1
  have h : Function.Surjective
      (algebraMap (X.S.presheaf.stalk (a.f (genericPoint W.S))) X.S.functionField) := by
    rw [he]
    intro t
    refine ⟨t,?_⟩
    change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) t = t
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  obtain ⟨u,hu⟩ := h f
  refine ⟨u,hu,?_⟩
  rw [← hu,← a.pull_stalk]
  change _ = W.S.presheaf.stalkSpecializes (specializes_refl (genericPoint W.S)) _
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- Choose a single real Cartier representative which is at once a pullback
by valuation and a restriction in the rational frame convention. -/
theorem pull_representative (a : Modification W X) (hx : IsNormal X.S)
    {D : Divisor X} (hd : RCartier D) :
    ∃ G : Divisor W, PullsTo a D G ∧ Restricts a.f D G ∧ RCartier G := by
  obtain ⟨n,c,A,ha,rfl⟩ := hd
  choose B hb hc using fun i => (ha i).pull hx a
  have hr (i) : RestrictsCartier a.f (A i) (B i) := by
    obtain ⟨V,t,hv,ht,he⟩ := ha i (a.f (genericPoint W.S))
    refine ⟨ha i,hc i,t,a.pull t,⟨V,hv,ht,he⟩,(map_ne_zero a.pull).mpr ht,fun Q => ?_⟩
    obtain ⟨O,f,ho,hf,hg⟩ := ha i (a.f Q.val)
    have ho' : EquationOn (A i) O f := ⟨hf,hg⟩
    refine ⟨f,a.pull (f/t),⟨O,ho,hf,hg⟩,restriction_modification a _,
      (map_ne_zero a.pull).mpr (div_ne_zero hf ht),?_⟩
    rw [← map_mul,mul_comm t,div_mul_cancel₀ _ ht]
    exact (hb i Q).unique (ho'.pullCoeff a Q ho) hx
  have hp (s : Finset (Fin n)) :
      PullsTo a (∑ i ∈ s, c i • A i) (∑ i ∈ s, c i • B i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact fun P => ⟨⊤,0,Fin.elim0,Fin.elim0,trivial,fun i => Fin.elim0 i,
        fun _ _ => by simp,by simp⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm, add_comm (c i • B i)]
      exact pullbackLinear a _ _ _ _ ih (hb i) (c i)
  exact ⟨_, hp Finset.univ, ⟨n,c,A,B,hr,rfl,rfl⟩, ⟨n,c,B,hc,rfl⟩⟩

end BCHM.Session1
end