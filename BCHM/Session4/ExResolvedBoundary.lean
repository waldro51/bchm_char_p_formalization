module

public import BCHM.Session4.ExSNC
import BCHM.Session4.ExRationalLC
import BCHM.Session2.DilutionRegular

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] {X W : Variety k}

theorem genericNotMemSupport (D : Divisor X) : genericPoint X.S ∉ support D := by
  simp only [support, Set.mem_iUnion]
  rintro ⟨Q, _, hQ⟩
  have heq : Q.val = genericPoint X.S :=
    ((specializes_iff_mem_closure.mpr hQ).antisymm
      ((genericPoint_spec X.S).specializes trivial)).eq
  have hzero : Order.coheight (genericPoint X.S) = 0 := Order.coheight_top _
  have hQ' := Q.property
  rw [heq, hzero] at hQ'
  exact zero_ne_one hQ'

/-- Away from the resolved closed set the modification is an
isomorphism, so a divisor with the specified pushforward is zero there. -/
theorem resolvedSupportOfPush (a : Modification W X) {B : Divisor X} {G : Divisor W}
    (hG : PushesTo a G B) (T : Closeds W.S)
    (hB : ∀ x, a.f x ∈ support B → x ∈ T)
    (hTex : ∀ x, ¬ IsoAt a.f (a.f x) → x ∈ T) : support G ⊆ T := by
  simp only [support, Set.iUnion_subset_iff]
  intro Q hQ y hy
  suffices hQT : Q.val ∈ T by
    exact (closure_minimal (Set.singleton_subset_iff.mpr hQT) T.isClosed) hy
  by_contra hQT
  have hiso : IsoAt a.f (a.f Q.val) :=
    Classical.not_not.mp (fun hh => hQT (hTex Q.val hh))
  obtain ⟨V, hV, hIso⟩ := hiso
  let Q₀ : (a.f ⁻¹ᵁ V).toScheme := ⟨Q.val, hV⟩
  have hcoheight : Order.coheight (a.f Q.val) = 1 := by
    calc
      _ = Order.coheight ((a.f ∣_ V) Q₀) := by
        rw [← morphismRestrict_base_coe a.f V Q₀]
        exact coheight_eq_of_isOpenImmersion V.ι
      _ = Order.coheight Q₀ := coheight_eq_of_isOpenImmersion (a.f ∣_ V)
      _ = Order.coheight Q.val := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι).symm
      _ = 1 := Q.property
  let R : Prime X := ⟨a.f Q.val, hcoheight⟩
  have hBR : B R ≠ 0 := (hG R Q rfl) ▸ Finsupp.mem_support_iff.mp hQ
  have hm : a.f Q.val ∈ support B := Set.mem_iUnion.mpr
    ⟨R, Set.mem_iUnion.mpr ⟨Finsupp.mem_support_iff.mpr hBR,
      subset_closure (Set.mem_singleton _)⟩⟩
  exact hQT (hB _ hm)

theorem supportAddSmulSubset (G N : Divisor W) (t : ℝ) :
    support (G+t • N) ⊆ support G ∪ support N := by
  rintro y hy
  simp only [support, Set.mem_iUnion] at hy
  obtain ⟨Q, hQ, hy⟩ := hy
  have hn := Finsupp.mem_support_iff.mp hQ
  by_cases hG : G Q = 0
  · have hN : N Q ≠ 0 := by
      intro hz
      exact hn (by simp [hG, hz])
    exact Or.inr (Set.mem_iUnion.mpr ⟨Q, Set.mem_iUnion.mpr ⟨Finsupp.mem_support_iff.mpr hN, hy⟩⟩)
  · exact Or.inl (Set.mem_iUnion.mpr ⟨Q, Set.mem_iUnion.mpr ⟨Finsupp.mem_support_iff.mpr hG, hy⟩⟩)

/-- Prescribe exceptional coefficients on a strict resolution. The
coefficient changes are supported on the exceptional primes and the
adjusted boundary is supported in the resolved crossing divisor. -/
theorem adjustedBoundary (a : Modification W X) (hw : IsNormal W.S)
    {K B : Divisor X} {L P J : Divisor W} (hL : PushesTo a L K)
    (hP : PushesTo a P (K+B)) (hJ : ∀ Q, J Q ≠ 0 ↔ Exceptional a Q)
    (T : Closeds W.S) (hB : ∀ x, a.f x ∈ support B → x ∈ T)
    (hTex : ∀ x, ¬ IsoAt a.f (a.f x) → x ∈ T)
    (hStrict : ∀ x, StrictAt W.S T x) (c : Prime W → ℝ) :
    ∃ (G E : Divisor W), L+G = P+E ∧ PushesTo a G B ∧
      (∀ Q, E Q = if Exceptional a Q then c Q-(P-L) Q else 0) ∧
      (∀ Q, Exceptional a Q → G Q = c Q) ∧ (∀ x, SNCAt G x) := by
  let E : Divisor W := Finsupp.onFinset J.support
    (fun Q => if Exceptional a Q then c Q-(P-L) Q else 0) (by
      intro Q hQ
      by_cases hEx : Exceptional a Q
      · exact Finsupp.mem_support_iff.mpr ((hJ Q).mpr hEx)
      · exact (hQ (ite_eq_right hEx)).elim)
  let G := P-L+E
  have hE (Q : Prime W) : E Q = if Exceptional a Q then c Q-(P-L) Q else 0 :=
    Finsupp.onFinset_apply
  have hGp : PushesTo a G B := by
    intro R Q hRQ
    have hne : ¬ Exceptional a Q := by simp [Exceptional, hRQ, R.property]
    change (P-L+E) Q = B R
    rw [Finsupp.add_apply, hE, ite_eq_right hne, add_zero, Finsupp.sub_apply,
      hP R Q hRQ, hL R Q hRQ, Finsupp.add_apply, add_sub_cancel_left]
  have hGex (Q : Prime W) (hQ : Exceptional a Q) : G Q = c Q := by
    change (P-L+E) Q = c Q
    rw [Finsupp.add_apply, hE, ite_eq_left hQ]
    ring
  have hGsub := resolvedSupportOfPush a hGp T hB hTex
  refine ⟨G, E, ?_, hGp, hE, hGex, fun x => sncAtOfStrictAt hw T G hGsub x (hStrict x)⟩
  dsimp [G]
  abel

/-- Raising each exceptional coefficient strictly above both the
crepant coefficient and zero gives a klt boundary on the strict resolution. -/
theorem adjustedKltBoundary [IsAlgClosed k] (a : Modification W X) (hw : IsNormal W.S)
    {K B : Divisor X} {L P J : Divisor W} (h : KltPair K B) (hLc : IsCanonical L)
    (hL : PushesTo a L K) (hP : PullsTo a (K+B) P)
    (hJ : ∀ Q, J Q ≠ 0 ↔ Exceptional a Q)
    (T : Closeds W.S) (hB : ∀ x, a.f x ∈ support B → x ∈ T)
    (hTex : ∀ x, ¬ IsoAt a.f (a.f x) → x ∈ T)
    (hStrict : ∀ x, StrictAt W.S T x) :
    ∃ (G E : Divisor W), KltPair L G ∧ (∀ x, SNCAt G x) ∧ L+G = P+E ∧
      PushesTo a G B ∧ 0 ≤ E ∧ (∀ Q, 0 < E Q ↔ Exceptional a Q) := by
  let c (Q : Prime W) : ℝ := (max 0 ((P-L) Q)+1)/2
  have hPp := pullPush a h.1.1 hw h.1.2.2 hP
  obtain ⟨G, E, hGE, hGp, hEc, hGex, hSNC⟩ :=
    adjustedBoundary a hw hL hPp hJ T hB hTex hStrict c
  obtain ⟨K₁, hK₁, hK₁p, hdisc⟩ := h.2.2 W hw a
  have hK₁L : K₁ = L :=
    (canonicalLift a h.1.1 hw K h.1.2.1).unique ⟨hK₁, hK₁p⟩ ⟨hLc, hL⟩
  have hLt (Q : Prime W) : (P-L) Q < 1 := by
    obtain ⟨d, hd, hlt⟩ := hdisc Q
    rw [hK₁L, (pullbackCoeffUnique h.1.1 hw a Q (K+B) h.1.2.2).unique hd (hP Q)] at hlt
    simpa only [Finsupp.sub_apply] using sub_lt_iff_lt_add.mpr hlt
  have hposE (Q : Prime W) (hQ : Exceptional a Q) : 0 < E Q := by
    rw [hEc, ite_eq_left hQ]
    change 0 < (max 0 ((P-L) Q)+1)/2-(P-L) Q
    linarith only [le_max_right 0 ((P-L) Q), hLt Q]
  have hnonnegE : 0 ≤ E := by
    intro Q
    by_cases hQ : Exceptional a Q
    · exact (hposE Q hQ).le
    · simp [hEc, hQ]
  have hbd (Q : Prime W) : 0 ≤ G Q ∧ G Q < 1 := by
    by_cases hQ : Exceptional a Q
    · rw [hGex Q hQ]
      have hMax : max 0 ((P-L) Q) < 1 := max_lt zero_lt_one (hLt Q)
      have hMax0 : 0 ≤ max 0 ((P-L) Q) := le_max_left _ _
      change 0 ≤ (max 0 ((P-L) Q)+1)/2 ∧ (max 0 ((P-L) Q)+1)/2 < 1
      constructor <;> linarith only [hMax, hMax0]
    · have hco : Order.coheight (a.f Q.val) = 1 := by simpa [Exceptional] using hQ
      let R : Prime X := ⟨a.f Q.val, hco⟩
      refine ⟨(hGp R Q rfl).symm ▸ h.2.1 R, ?_⟩
      have heq : G Q = (P-L) Q := by
        have he := congrArg (fun D : Divisor W => D Q) hGE
        simp only [Finsupp.add_apply, hEc, ite_eq_right hQ, add_zero] at he
        simp only [Finsupp.sub_apply]
        linarith
      exact heq ▸ hLt Q
  have hRG := Dilution.realCartierOnRegular hw (fun x => (hSNC x).1) (L+G)
  have hs : SubPair L G := ⟨hw, hLc, hRG⟩
  let i := Modification.identity W
  have hiL : PushesTo i L L := fun _ _ he => congrArg L (Subtype.ext he)
  obtain ⟨J', hJ', _, hJ'p⟩ := pullbackExists hw hw i (L+G) hRG
  have hj : J' = L+G := Finsupp.ext fun Q => hJ'p Q Q rfl
  have hiG : PullsTo i (L+G) (L+G) := hj ▸ hJ'
  have hk : Klt L G :=
    (kltOnResolution L G hs i hw L G hLc hiL hiG hSNC).mpr (fun Q => (hbd Q).2)
  exact ⟨G, E, ⟨hs, fun Q => (hbd Q).1, hk⟩, hSNC, hGE, hGp, hnonnegE,
    fun Q => ⟨fun hpos => by
      by_contra hQ
      rw [hEc, ite_eq_right hQ] at hpos
      exact (lt_irrefl 0 hpos), hposE Q⟩⟩

end BCHM.Session4
