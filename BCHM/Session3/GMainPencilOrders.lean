module

public import BCHM.Divisors
public import BCHM.Types.Graphs
import BCHM.Session2.ResolutionStalk
import Mathlib.Tactic.Linarith

/-! Minimal order of a chosen general member persists when the
pencil extracts the prime over a codimension-two crossing. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y : Variety k} {K B : Divisor X}

theorem local_order_le (a : Modification Y X) (E : Prime Y) (hx : IsNormal X.S)
    {f g : X.F} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ∀ P : Prime X, a.f E.val ∈ P.locus → ord P g ≤ ord P f) :
    ord E (a.pull g) ≤ ord E (a.pull f) := by
  let S := {P : Prime X | ord P (f/g) < 0}
  have hs : S.Finite :=
    (finiteOrderSupport (f/g)).subset (fun _ h => ne_of_lt h)
  let V : X.S.Opens := ⟨(⋃ P ∈ S, P.locus)ᶜ,
    (hs.isClosed_biUnion (fun _ _ => isClosed_closure)).isOpen_compl⟩
  have hv : a.f E.val ∈ V := by
    intro hc
    obtain ⟨P,hP,hc⟩ := Set.mem_iUnion₂.mp hc
    have hn : 0 ≤ ord P (f/g) := by
      rw [ord,Scheme.ord_div _ hf hg]
      exact sub_nonneg.mpr (h P hc)
    exact hn.not_gt hP
  have : Nonempty V := ⟨⟨_,hv⟩⟩
  obtain ⟨s,hs,_⟩ := regularInCodimensionOne hx V (f/g) (by
    intro P hP
    exact not_lt.mp fun h => hP (Set.mem_iUnion₂.mpr ⟨P,h,subset_closure (Set.mem_singleton _)⟩))
  have hn := a.pull_germ_nonneg E (specializes_refl _) (X.S.presheaf.germ V _ hv s)
  change 0 ≤ (ord E (a.pull (algebraMap _ X.S.functionField
    (X.S.presheaf.germ V _ hv s))) : ℝ) at hn
  rw [X.S.algebraMap_germ_eq_germToFunctionField hv,hs,map_div₀,ord,
    Scheme.ord_div _ ((map_ne_zero _).mpr hf) ((map_ne_zero _).mpr hg),
    Int.cast_sub,sub_nonneg] at hn
  exact_mod_cast hn

theorem crossing_support {x : X.S} (h : SNCAt B x) (hd : Order.coheight x = 2)
    (S A : Prime X) (hs : B S = 1) (ha : B A = 1) (hne : S ≠ A)
    (hS : x ∈ S.locus) (hA : x ∈ A.locus)
    (P : Prime X) (hP : x ∈ P.locus) (hp : B P ≠ 0) : B P = 1 := by
  obtain ⟨_,n,_,hn,_,j,hj,_⟩ := h
  have hdim : Order.coheight x = n := by
    rw [ringKrullDim_stalk_eq_coheight] at hn
    exact_mod_cast hn
  have hn' : n = 2 := by exact_mod_cast hdim.symm.trans hd
  let I := {Q : Prime X // B Q ≠ 0 ∧ x ∈ Q.locus}
  let s : I := ⟨S,hs.trans_ne one_ne_zero,hS⟩
  let a : I := ⟨A,ha.trans_ne one_ne_zero,hA⟩
  let p : I := ⟨P,hp,hP⟩
  have hsa : (j s).val ≠ (j a).val := fun e =>
    hne (congrArg Subtype.val (hj (Fin.ext e)))
  have he : (j p).val = (j s).val ∨ (j p).val = (j a).val := by omega
  rcases he with he|he
  · exact (congrArg (fun i : I => B i.val) (hj (Fin.ext he))).trans hs
  · exact (congrArg (fun i : I => B i.val) (hj (Fin.ext he))).trans ha

/-- The lower bound on the fractional boundary forces all residual
orders to vanish at the generic crossing. -/
theorem pencil_minimum (a : Modification Y X) (E : Prime Y)
    (hy : IsNormal Y.S) (h : Dlt K B)
    (hc : LogDiscrepancy a K B E 0) (hd : Order.coheight (a.f E.val) = 2)
    (S A : Prime X) (hs : B S = 1) (ha : B A = 1) (hne : S ≠ A)
    (hS : a.f E.val ∈ S.locus) (hA : a.f E.val ∈ A.locus)
    {f g : X.F} (hf : f ≠ 0) (hg : g ≠ 0)
    (hf' : ∀ P, 0 ≤ ord P f)
    (hg' : ∀ P, B P ≠ 1 → 0 < ord P g → B P ≠ 0)
    (hmin : ∀ P, B P = 1 → ord P g ≤ ord P f) :
    ord E (a.pull g) ≤ ord E (a.pull f) := by
  obtain ⟨hdlt,V,hsnc,hV⟩ := h
  have hx := hsnc _ (hV Y hy a E hc)
  apply local_order_le a E hdlt.2.1.1 hf hg
  intro P hP
  by_cases he : B P = 1
  · exact hmin _ he
  refine le_trans (not_lt.mp fun hpos => ?_) (hf' P)
  exact he (crossing_support hx hd S A hs ha hne hS hA P hP (hg' P he hpos))

variable {T : Variety k} {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {n : ℕ} {g : Fin n → T.F} {t : ℚ} {e : T.F ≃+* X.F}

/-- On the complement of the reduced floor the original weighted
functions still occur in the boundary. On the floor all the chosen
general members attain the least order among the given generators. -/
structure MarkOrders (M : Marks Z) (I : Finset T.F) (t : ℚ) (g : Fin n → T.F)
    (e : T.F ≃+* X.F) (B : Divisor X) : Prop where
  generators : ∀ f ∈ I, f ≠ 0 ∧ ∀ P, 0 ≤ ord P (e f)
  marks : ∀ i P, 0 ≤ ord P (e (M.f i))
  general : ∀ i, g i ∈ spanOf T I ∧ g i ≠ 0 ∧ ∀ P, 0 ≤ ord P (e (g i))
  positive : 0 < t
  length : 0 < n
  bound : ∀ P : Prime X, B P ≠ 1 →
    (∑ i, (M.e i : ℝ) * (ord P (e (M.f i)) : ℝ)) +
      ((t:ℝ) / n) * ∑ i, (ord P (e (g i)) : ℝ) ≤ B P
  minimum : ∀ (P : Prime X), B P = 1 → ∀ i f, f ∈ I → ord P (e (g i)) ≤ ord P (e f)

theorem MarkOrders.transfer (h : MarkOrders M I t g e B)
    {d : T.F ≃+* Y.F} {A : Divisor Y}
    (he : ∀ Q : Prime Y, ∃ P : Prime X, A Q = B P ∧ ∀ f, ord Q (d f) = ord P (e f)) :
    MarkOrders M I t g d A := by
  refine ⟨fun f hf => ⟨(h.generators f hf).1,fun Q => ?_⟩,fun i Q => ?_,
    fun i => ⟨(h.general i).1,(h.general i).2.1,fun Q => ?_⟩,
    h.positive,h.length,fun Q hQ => ?_,fun Q hQ i f hf => ?_⟩
  · obtain ⟨P,_,ho⟩ := he Q
    rw [ho];exact (h.generators _ hf).2 _
  · obtain ⟨P,_,ho⟩ := he Q
    rw [ho];exact h.marks i _
  · obtain ⟨P,_,ho⟩ := he Q
    rw [ho];exact (h.general i).2.2 _
  · obtain ⟨P,hP,ho⟩ := he Q
    simp only [ho,hP]
    exact h.bound _ (hP.symm.trans_ne hQ)
  · obtain ⟨P,hP,ho⟩ := he Q
    rw [ho,ho]
    exact h.minimum _ (hP.symm.trans hQ) i _ hf

theorem MarkOrders.transform (h : MarkOrders M I t g e B)
    {W : Variety k} {π : X.S ⟶ W.S} (φ : BirationalContraction π) (hx : IsNormal X.S)
    {A : Divisor φ.Y} (hb : TransformsTo φ B A) :
    MarkOrders M I t g ((e.trans φ.a.pull).trans φ.b.pull.symm) A := by
  apply h.transfer
  intro Q
  obtain ⟨J,hJ⟩ := (φ.b.primeOver φ.normal Q).exists
  let P : Prime X := ⟨φ.a.f J.val,φ.noExtraction J (by rw [hJ];exact Q.property)⟩
  refine ⟨P,hb J P Q rfl hJ,fun f => ?_⟩
  change ord Q (φ.b.pull.symm (φ.a.pull (e f))) = _
  rw [← φ.b.ord_pull φ.normal φ.normalW J Q hJ,φ.b.pull.apply_symm_apply,
    φ.a.ord_pull hx φ.normalW J P rfl]

theorem MarkOrders.fraction (h : MarkOrders M I t g e B)
    (P : Prime X) (hP : B P ≠ 1) (i : Fin n) (hi : 0 < ord P (e (g i))) :
    B P ≠ 0 := by
  have ho : 0 < ∑ j, (ord P (e (g j)) : ℝ) := by
    apply Finset.sum_pos' (fun j _ => by exact_mod_cast (h.general j).2.2 P)
    exact ⟨i,Finset.mem_univ _,by exact_mod_cast hi⟩
  have ht : 0 < (t:ℝ) / n := div_pos (by exact_mod_cast h.positive) (by exact_mod_cast h.length)
  have hm : 0 ≤ ∑ j, (M.e j : ℝ) * (ord P (e (M.f j)) : ℝ) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast M.effective j)
      (by exact_mod_cast h.marks j P)
  exact ((add_pos_of_nonneg_of_pos hm (mul_pos ht ho)).trans_le (h.bound P hP)).ne'

theorem MarkOrders.lift (h : MarkOrders M I t g e B)
    (a : Modification Y X) (E : Prime Y) (hy : IsNormal Y.S) (hdlt : Dlt K B)
    (hc : LogDiscrepancy a K B E 0) (hd : Order.coheight (a.f E.val) = 2)
    (S A : Prime X) (hs : B S = 1) (ha : B A = 1) (hne : S ≠ A)
    (hS : a.f E.val ∈ S.locus) (hA : a.f E.val ∈ A.locus)
    {G : Divisor Y} (hE : G E = 1)
    (hG : ∀ Q : Prime Y, Q ≠ E → ∃ P : Prime X, a.f Q.val = P.val ∧ G Q = B P) :
    MarkOrders M I t g (e.trans a.pull) G := by
  have hx := hdlt.1.2.1.1
  have nonneg (f : T.F) (hf : f ≠ 0) (hreg : ∀ P, 0 ≤ ord P (e f)) (Q : Prime Y) :
      0 ≤ ord Q ((e.trans a.pull) f) := by
    simpa [ord] using (local_order_le a Q hx ((map_ne_zero _).mpr hf) one_ne_zero
      (fun P _ => by simpa [ord] using hreg P))
  refine ⟨fun f hf => ⟨(h.generators f hf).1,nonneg f
    (h.generators f hf).1 (h.generators f hf).2⟩,
    fun i => nonneg _ (M.regular i).2 (h.marks i),
    fun i => ⟨(h.general i).1,(h.general i).2.1,
      nonneg _ (h.general i).2.1 (h.general i).2.2⟩,
    h.positive,h.length,fun Q hQ => ?_,fun Q hQ i f hf => ?_⟩
  · obtain ⟨P,hp,he⟩ := hG Q (by rintro rfl;exact hQ hE)
    simp only [RingEquiv.trans_apply,a.ord_pull hx hy Q P hp,he]
    exact h.bound _ (he.symm.trans_ne hQ)
  · by_cases he : Q = E
    · subst Q
      exact pencil_minimum a E hy hdlt hc hd S A hs ha hne hS hA
        ((map_ne_zero e).mpr (h.generators f hf).1) ((map_ne_zero e).mpr (h.general i).2.1)
        (h.generators f hf).2 (fun P hp => h.fraction P hp i)
        (fun P hP => h.minimum P hP i f hf)
    obtain ⟨P,hp,hP⟩ := hG Q he
    simp only [RingEquiv.trans_apply,a.ord_pull hx hy Q P hp]
    exact h.minimum P (hP.symm.trans hQ) i f hf

end BCHM.Graphs
end
