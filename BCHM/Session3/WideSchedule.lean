module

public import BCHM.Session3.WideBasis
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice

/-! Enumerating a growing collection of functions. The order produced
at any step may supply new generators for the later steps. -/
@[expose] public noncomputable section
open Filter Submodule
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Wide
variable {k : Type u} [Field k] {T : Variety k}

private def schedule {α : Type u} (d : α) (ask : (ℕ → α) → ℕ → ℕ → α) (n : ℕ) : α :=
  ask (fun i => if h : i < n then schedule d ask i else d) n.unpair.1 n.unpair.2
termination_by n

private lemma schedule_pair {α : Type u} (d : α) (ask : (ℕ → α) → ℕ → ℕ → α)
    (he : ∀ (f g : ℕ → α) (i j : ℕ), (∀ l < i, f l = g l) → ask f i j = ask g i j)
    (i j : ℕ) : schedule d ask (Nat.pair i j) = ask (schedule d ask) i j := by
  rw [schedule,Nat.unpair_pair]
  apply he
  intro l hl
  exact dif_pos (hl.trans_le (Nat.left_le_pair i j))

def front {α : Type*} (f : ℕ → α) (n : ℕ) : Set α := f '' Set.Iio n

lemma front_finite {α : Type*} (f : ℕ → α) (n : ℕ) : (front f n).Finite :=
  (Set.finite_Iio n).image f

lemma front_mono {α : Type*} (f : ℕ → α) : Monotone (front f) :=
  fun _ _ h => Set.image_mono (Set.Iio_subset_Iio h)

lemma front_contains {α : Type*} {f : ℕ → α} (F : Finset α)
    (hF : (F : Set α) ⊆ Set.range f) : ∃ i, (F : Set α) ⊆ front f i := by
  refine (front_mono f).directed_le.exists_mem_subset_of_finset_subset_biUnion ?_
  intro x hx
  obtain ⟨i,rfl⟩ := hF hx
  exact Set.mem_iUnion.mpr ⟨i+1,i,lt_add_one i,rfl⟩

private theorem count_finsets {α : Type*} (A : Set α) (hA : A.Countable) :
    {F : Finset α | (F : Set α) ⊆ A}.Countable := by
  refine ((Set.countable_ofPred_finite_subset hA).preimage
    (show Function.Injective (fun F : Finset α => (F : Set α)) from Finset.coe_injective)).mono ?_
  exact fun F h => ⟨F.finite_toSet,h⟩

private def cutList (a : (T.F → ℝ) × ℚ × Finset T.F) : Finset T.F :=
  if hv : Weight T a.1 then
    (generators (space a.2.2 ⊓ cut hv (p := fun t => (a.2.1:ℝ) ≤ t)
      (fun _ _ h b => le_trans b h))).choose
  else ∅

private def testList (Y : Chart T) (s : Finset (Code T)) : Finset T.F :=
  if h : ∃ F, Test Y s F then h.choose else ∅

private def requests (Y : Chart T) (A S : Set T.F) (V : Set (T.F → ℝ)) : Set T.F :=
  (A ∪ (⋃ a ∈ V ×ˢ (Set.univ ×ˢ {F : Finset T.F | (F : Set T.F) ⊆ S}),
    (cutList a : Set T.F)) ∪
    (⋃ s ∈ {s : Finset (Code T) | Names s S}, (testList Y s : Set T.F))) ∩ (Y.C \ {0})

private lemma requests_countable (Y : Chart T) {A S : Set T.F} {V : Set (T.F → ℝ)}
    (ha : A.Countable) (hs : S.Countable) (hv : V.Countable) :
    (requests Y A S V).Countable := by
  have hf := count_finsets S hs
  have hc := hf.prod (hf.prod (Set.countable_univ (α := ℚ)))
  have hn : {s : Finset (Code T) | Names s S}.Countable :=
    by
      refine (count_finsets _ hc).mono ?_
      intro s h
      change Names s S at h
      change (s : Set (Code T)) ⊆ _
      intro a ha
      exact ⟨(h a ha).1,(h a ha).2,trivial⟩
  apply Set.Countable.mono Set.inter_subset_left
  refine (ha.union ?_).union ((hn.biUnion_iff).mpr fun s _ => (testList Y s).countable_toSet)
  exact ((hv.prod ((Set.countable_univ (α := ℚ)).prod hf)).biUnion_iff).mpr
    fun a _ => (cutList a).countable_toSet

lemma choose_list (Y : Chart T) (A : Set T.F) (ha : A.Countable) (ha' : A.Nonempty)
    (hm : A ⊆ Y.C \ {0}) (hs : letI := T.scalars; Y.C ⊆ Submodule.span k A)
    (orders : (ℕ → T.F) → ℕ → T.F → ℝ)
    (horders : ∀ f g : ℕ → T.F, ∀ i, (∀ j < i, f j = g j) → orders f i = orders g i) :
    ∃ f : ℕ → T.F, Complete Y f (orders f) := by
  obtain ⟨d,hd⟩ := ha'
  have mem (S : Set T.F) (V : Set (T.F → ℝ)) : A ⊆ requests Y A S V :=
    fun _ hx => ⟨Or.inl (Or.inl hx),hm hx⟩
  have entry (S : Set T.F) (V : Set (T.F → ℝ)) (hs : S.Finite) (hv : V.Finite) :
      ∃ g : ℕ → T.F, requests Y A S V = Set.range g :=
    (requests_countable Y ha hs.countable hv.countable).exists_eq_range ⟨d,mem S V hd⟩
  choose g hg using entry
  let ask (f : ℕ → T.F) (i : ℕ) :=
    g (front f i) (front (orders f) i) (front_finite ..) (front_finite ..)
  have congr (f r : ℕ → T.F) (i j : ℕ) (he : ∀ l < i, f l = r l) :
      ask f i j = ask r i j := by
    have ha : front f i = front r i := Set.image_congr (fun l hl => he l hl)
    have hb : front (orders f) i = front (orders r) i :=
      Set.image_congr (fun l hl => horders f r l (fun m hm => he _ (hm.trans hl)))
    unfold ask
    congr
  let f := schedule d ask
  have all (n) : requests Y A (front f n) (front (orders f) n) ⊆ Set.range f := by
    rw [hg _ _ (front_finite ..) (front_finite ..)]
    rintro _ ⟨i,rfl⟩
    exact ⟨Nat.pair n i,schedule_pair d ask congr n i⟩
  have hr : Set.range f ⊆ Y.C \ {0} := by
    rintro _ ⟨n,rfl⟩
    obtain ⟨i,j,e⟩ : ∃ i j, n = Nat.pair i j := ⟨_,_,(Nat.pair_unpair n).symm⟩
    rw [e,show f (Nat.pair i j) = ask f i j from schedule_pair d ask congr i j]
    have hmem : ask f i j ∈ requests Y A (front f i) (front (orders f) i) := by
      rw [hg _ _ (front_finite ..) (front_finite ..)]
      exact Set.mem_range_self j
    exact hmem.2
  letI := T.scalars
  refine ⟨f,⟨hr,fun _ hx => span_mono ((mem _ _).trans (all 0)) (hs hx)⟩,?_,?_⟩
  · intro i hi q F hF
    obtain ⟨l,hl⟩ := front_contains F hF
    let n := max l (i+1)
    let a := (orders f i,q,F)
    have hmem : a ∈ front (orders f) n ×ˢ
        (Set.univ ×ˢ {H : Finset T.F | (H : Set T.F) ⊆ front f n}) :=
      ⟨⟨i,lt_of_lt_of_le (lt_add_one i) (le_max_right ..),rfl⟩,trivial,
        hl.trans (front_mono f (le_max_left ..))⟩
    have hgen : 0 ∉ cutList a ∧ space (cutList a) = space F ⊓
        cut hi (p := fun t => (q:ℝ) ≤ t) (fun _ _ h b => le_trans b h) := by
      rw [cutList,dif_pos (show Weight T a.1 from hi)]
      exact (generators _).choose_spec
    refine ⟨cutList a,fun x hx => all n ⟨Or.inl (Or.inr
      (Set.mem_iUnion₂.mpr ⟨a,hmem,hx⟩)),?_,fun h => hgen.1 (h ▸ hx)⟩,hgen.2⟩
    have hxx : x ∈ space (cutList a) := subset_span hx
    rw [hgen.2] at hxx
    have hx' : x ∈ space F := hxx.1
    have hm' : x ∈ span k (Set.range f) := span_mono hF hx'
    exact (show (span k (Set.range f) : Set T.F) ⊆ Y.C from by
      exact span_in_complement Y hr) hm'
  intro s hname htest
  let F := s.biUnion fun a => a.1 ∪ a.2.1
  have hF : (F : Set T.F) ⊆ Set.range f := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_union.mp hx).elim ((hname a ha).1 ·) ((hname a ha).2 ·)
  obtain ⟨n,hn⟩ := front_contains F hF
  have hin : Names s (front f n) := by
    intro a ha
    exact ⟨fun _ h => hn (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_union_left _ h⟩),
      fun _ h => hn (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_union_right _ h⟩)⟩
  have hg : Test Y s (testList Y s) := by rw [testList,dif_pos htest];exact htest.choose_spec
  exact ⟨testList Y s,fun _ hx => all n ⟨Or.inr (Set.mem_iUnion₂.mpr ⟨s,hin,hx⟩),hg.1 hx⟩,hg⟩

end BCHM.Graphs.Wide
end
