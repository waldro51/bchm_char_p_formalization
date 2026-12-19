module
public import BCHM.Session3.GenericTreeCofinal
public import BCHM.Session3.GenericMarking
import BCHM.Session3.GenericRows
import Mathlib.Tactic.Linarith

/-! Persistence with thresholds computed only over marked points.
The earlier transition history is retained. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical

universe u
namespace BCHM.Graphs.Generic.Tree
variable {k : Type u} [Field k] {T : Variety k} {Z Y X : Chart T} {n : ℕ}

/-- The uniform interval estimates on the normalized floor. -/
structure Gap (T : Variety k) : Prop where
  floor {Z : Chart T} (B : Marks Z) (c : ℝ) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ X Y I t, Selected B X Y I t c ρ →
      ∀ d, 0 < d → d ≤ c → FloorTest Y B I d
  balance {Z : Chart T} (B : Marks Z) (c : ℝ) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ X Y I t, Selected B X Y I t c ρ →
      (Y.q:ℝ) < B.val Y.v + c*idealOrder I Y.v →
      CloseRows Y B I c ∧ ((¬∃ r : ℚ, c = r) → ∃ d > c, CloseRows Y B I d)

/-- Fixed-chart facts independent of any choice of descendants. -/
structure Facts (T : Variety k) : Prop where
  subtract {X : Variety k} {K B D : Divisor X} (hq : QFactorial X) (hb : 0 ≤ B)
      (hd : 0 ≤ D) (h : Plt K (B+D)) : Plt K B
  fixed (Z : Chart T) : Z.PrimeOrder Z.v ∧ Z.Q Z.v Z.q ∧ 0 < Z.q
  compact (Z : Chart T) : IsCompact {v : T.F → ℝ | ∃ d ≤ 1, Z.Q v d}
  limit (Z X : Chart T) (ha : Descendant Z X) (B : Marks Z) (hb : Positive Z B.val Z.m 0)
      (a : ℝ) (hp' : 0 < a) (R : Tower B X a) :
    ∃ (u : T.F → ℝ) (d : ℝ), X.Q u d ∧ d - B.val u ≤ 1 ∧
      NonnegativeOn X.C u ∧ X.AtPoint u ∧
      ∀ f ∈ X.m, f ≠ 0 → 1/a ≤ u f
  strict (Z Y : Chart T) (ha : Descendant Z Y) (B : Marks Z) (I : Finset T.F)
      (hi : I.Nonempty) (hz : 0 ∉ I) (c : ℝ) (h : CloseRows Y B I c) :
    Supports Y B.val I c
  transport {Z X : Chart T} (ha : Descendant Z X)
      {v : T.F → ℝ} (h : X.AtPoint v) (hu : NonnegativeOn X.C v) :
    Z.AtPoint v ∧ NonnegativeOn Z.C v
  prime_minimum (I : Finset T.F) (hi : I.Nonempty) (hz : 0 ∉ I) (v : T.F → ℝ) :
    IsLeast {r | ∃ f ∈ I, f ≠ 0 ∧ r = v f} (idealOrder I v)
  saturation (a c q m : ℝ) (ha : 0 < a) (hac : a ≤ c)
      (hq : q ≤ 1) (hs : c*m ≤ q) (hm : 1/a ≤ m) :
    a = c ∧ q = 1 ∧ m = 1/c
  rational {Z Y : Chart T} (B : Marks Z) (I : Finset T.F)
      (hi : I.Nonempty) (hz : 0 ∉ I) (hpos : 0 < idealOrder I Y.v)
      {c : ℝ} (he : (Y.q:ℝ) = B.val Y.v + c * idealOrder I Y.v) :
    ∃ b : ℚ, c = b

variable {live : Chart T → Prop}

private theorem marked_support [IsAlgClosed k] (H : Inputs T n live) (A : Facts T) (G : Gap T)
    (Z : Chart T) (hZ : Live live Z) (B : Marks Z) (hb : Positive Z B.val Z.m 0)
    (c : ℝ) (hc : c = top live Z B.val) (hpos : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ (X Y : Chart T), Descendant Z X → Transition X Y →
      Y.Failed → Reach live Y Y → ∀ (I : Finset T.F), GeneratesIdeal X I →
      ∀ t : ℚ, c-ρ < (t:ℝ) → (t:ℝ) < threshold X B.val → MarkedPair Y B I t →
      B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q →
      FloorTest Y B I c ∧ Supports Y B.val I c ∧
        (Y.q:ℝ) ≤ B.val Y.v + c * idealOrder I Y.v := by
  obtain ⟨r,hr,hrc,hfloor⟩ := G.floor B c hpos
  obtain ⟨s,hs,hsc,hbal⟩ := G.balance B c hpos
  refine ⟨min r s,lt_min hr hs,(min_le_left _ _).trans_lt hrc,?_⟩
  intro X Y hX ha hY hrY I hI t ht ht' hm he
  have hdesc : Reach live Z Y := ⟨hX.tail ⟨ha,hY⟩,hrY.2⟩
  have sel (u : ℝ) (hu : min r s ≤ u) : Selected B X Y I t c u :=
    ⟨hX,ha,hY,hI,(sub_le_sub_left hu c).trans_lt ht,ht',hm,he⟩
  have htest := hfloor X Y I t (sel _ (min_le_left _ _)) c hpos le_rfl
  obtain ⟨M,hM,hb'⟩ := rebase hX B hb
  have hne : I.Nonempty := by
    obtain ⟨_,_,⟨v,d,_,_,hv,_⟩,-⟩ := H.minimum X M hb'
    by_contra hn
    have hempty : {t | ∃ f ∈ X.m, f ≠ 0 ∧ t = v f} = (∅ : Set ℝ) := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨f,hf,hf',_⟩
      obtain ⟨a,_,he'⟩ := hI.2.2 f hf
      exact hf' (by simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using he')
    rw [idealOrder,hempty,Real.sInf_empty] at hv
    exact lt_irrefl _ hv
  have hy : threshold Y M.val ≤ c := by rw [hM,hc];exact (bound H Z hZ B hb).2.2 Y hdesc
  have hA' : Z.A ⊆ X.A := hX.rings.1
  let D : Marks X := ⟨B.count,B.f,fun i => ⟨hA' (B.regular i).1,(B.regular i).2⟩,
    B.e,B.effective⟩
  have hi := H.invert X Y ha D I hne hI.2.1 hI.1 c hpos htest
  have hord := H.order hI hne (H.weight (H.fixed Y))
    (fun f hf => H.nonnegative (H.fixed Y) _ (ha.1 hf))
  have hinv : Inverted Y M.val X.m c := by
    rw [hM]
    intro v d s' hq hp' hv
    rw [hord,H.order hI hne (H.weight hq) (fun f hf' => hp'.1 f (ha.1 hf'))]
    exact hi v d s' hq hp' hv
  have hbound := H.round X Y ha M hb' c hpos hinv hy
  rw [hM,hord] at hbound
  refine ⟨htest,?_,hbound⟩
  rcases hbound.eq_or_lt with eq|lt
  · exact equalitySupport Y B.val I c hi eq
  · exact A.strict Z Y hdesc.1 B I hne hI.2.1 c
      (hbal X Y I t (sel _ (min_le_right _ _)) lt).1

private theorem marked_saturation (H : Inputs T n live) (A : Facts T)
    {B : Marks Z} (hZ : Live live Z) (hb : Positive Z B.val Z.m 0)
    {I : Finset T.F} {t : ℚ} {c ρ : ℝ} (hc : top live Z B.val = c)
    (hs : Selected B X Y I t c ρ) (hi : I.Nonempty) (h : Supports Y B.val I c)
    (hR : ∀ W, Reach live Y W → Nonempty (Tower B W (top live W B.val))) :
    ∀ W, Reach live Y W → top live W B.val = c ∧ ∀ d, Supports Y B.val I d → d ≤ c := by
  intro W hW
  obtain ⟨hX,hXY,hY,hI,-⟩ := hs
  have hdesc : Descendant Z Y := hX.tail ⟨hXY,hY⟩
  have hzw : Reach live Z W := ⟨hdesc.trans hW.1,hW.2⟩
  obtain ⟨ha,hac,-⟩ := hzw.bounds H hZ B hb
  rw [hc] at hac
  obtain ⟨R⟩ := hR W hW
  obtain ⟨u,q,hq,hle',hu,hp',hval⟩ := A.limit Z W hzw.1 B hb _ ha R
  obtain ⟨hcen,hn⟩ := A.transport hW.1 hp' hu
  have hQ := hW.inclusions.2.2.2 u q hq
  have hm : 1 / top live W B.val ≤ idealOrder I u := by
    obtain ⟨f,hf,hf0,he⟩ := (A.prime_minimum I hi hI.2.1 u).1
    have hsub : X.m ⊆ Y.m := hXY.2.1 ▸ Set.inter_subset_right
    exact (hval f (hW.1.rings.2.1 (hsub (hI.1 hf))) hf0).trans_eq he.symm
  have hsupport := h u q hQ hcen hn
  obtain ⟨he,hq',hm'⟩ := A.saturation _ c _ _ ha hac hle'
    (show c * idealOrder I u ≤ q - B.val u by linarith) hm
  refine ⟨he,fun d hd => ?_⟩
  have hm0 : 0 < idealOrder I u := (one_div_pos.mpr ha).trans_le hm
  apply noIncrease q (B.val u) c d _ hm0 _ (hd u q hQ hcen hn)
  have hc := ha.trans_le hac
  rw [hm',mul_one_div,div_self hc.ne']
  linarith

variable [IsAlgClosed k]

theorem persistent (H : Inputs T n live) (A : Facts T) (G : Gap T)
    (Z : Chart T) (hZ : Live live Z) (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    ∃ (c : ℚ) (X Y : Chart T), 0 < c ∧
      top live Z B.val = c ∧ Descendant Z X ∧ Transition X Y ∧ Y.Failed ∧ Reach live Y Y ∧
      ∀ W, Reach live Y W → top live W B.val = c := by
  let c := top live Z B.val
  have hpos := (bound H Z hZ B hb).1
  obtain ⟨r,hr,hr',hround⟩ := marked_support H A G Z hZ B hb c rfl hpos
  obtain ⟨s,hs,_,hbal⟩ := G.balance B c hpos
  obtain ⟨a,ha,hcof⟩ := cofinal H Z hZ B hb (G.floor B)
  let ρ := min r (min s a)
  have hρ : 0 < ρ := lt_min hr (lt_min hs ha)
  have hρr : ρ ≤ r := min_le_left ..
  have hρs : ρ ≤ s := (min_le_right ..).trans (min_le_left ..)
  have hρa : ρ ≤ a := (min_le_right ..).trans (min_le_right ..)
  let L : Set ℝ := {u | ∃ X, Reach live Z X ∧ u = threshold X B.val}
  have hne : L.Nonempty := ⟨_,Z,hZ.refl,rfl⟩
  obtain ⟨_,⟨X,hX,rfl⟩,hnear⟩ := exists_lt_of_lt_csSup hne (sub_lt_self c hρ)
  have hnear' : c-a < threshold X B.val := (sub_le_sub_left hρa c).trans_lt hnear
  obtain ⟨Y,I,t,hsel,hi,ho,_,hL⟩ := select H hX B hb (hρr.trans_lt hr') hnear ∅ (by simp)
  have hsel' (u : ℝ) (hu : ρ ≤ u) : Selected B X Y I t c u := by
    obtain ⟨hX',he,hy,hI,ht,hrest⟩ := hsel
    exact ⟨hX',he,hy,hI,(sub_le_sub_left hu c).trans_lt ht,hrest⟩
  obtain ⟨-,hxy,hy,hI,ht,ht',hm,hq⟩ := hsel' r hρr
  have hY : Reach live Z Y := hX.step hxy hL
  obtain ⟨-,hsupp,hle⟩ := hround X Y hX.1 hxy hy hL.refl I hI t ht ht' hm hq
  have hR (W : Chart T) (hw : Reach live Y W) : Nonempty (Tower B W (top live W B.val)) := by
    obtain ⟨M,he,hM⟩ := rebase hX.1 B hb
    have hxw : Descendant X W := Relation.ReflTransGen.head ⟨hxy,hy⟩ hw.1
    have ht := H.mono X W hxw M hM
    rw [he] at ht
    exact ⟨(hcof W (hY.trans hw) (hnear'.trans_le ht)).choose⟩
  have hsat := marked_saturation H A hZ hb rfl hsel hi hsupp hR
  have hrat : ∃ b : ℚ, c = b := by
    rcases hle.eq_or_lt with he|hlt
    · exact A.rational B I hi hI.2.1 ho he
    by_contra hirr
    obtain ⟨d,hd',hrows⟩ := (hbal X Y I t (hsel' s hρs) hlt).2 hirr
    have h := A.strict Z Y hY.1 B I hi hI.2.1 d hrows
    exact hd'.not_ge ((hsat Y hL.refl).2 d h)
  obtain ⟨b,hb'⟩ := hrat
  have hpb : 0 < (b:ℝ) := hb' ▸ (show 0 < c from hpos)
  refine ⟨b,X,Y,by exact_mod_cast hpb,hb',hX.1,hxy,hy,hL.refl,?_⟩
  exact fun W hw => (hsat W hw).1.trans hb'

theorem restartable (H : Inputs T n live) (A : Facts T) (G : Gap T)
    {β : (r : ℕ) → (Fin r → ℚ) → ℝ → Prop} (hβ : Marking.HasGap β)
    (Z : Chart T) (hZ : Live live Z) :
    ∃ R : WideTower Z, Marking.Refined R β ∧ R.Complete ∧ (∀ i, Reach live (R.P i) (R.P i)) ∧
      Marking.Restartable R (fun Y => Reach live Y Y) := by
  refine Marking.construct_restartable (Tree := Reach live) ?_ hβ Z hZ.1 hZ.refl
  refine ⟨fun h => h.1, fun h h' => ⟨h,h'.2⟩, fun h => h.2.refl,
    A.subtract,H.nonnegative,A.fixed,H.restore,H.minimum,H.mono,?_,
    fun X _ h => marked_support H A G X h.2, fun X _ h => persistent H A G X h.2,
    ?_,?_,A.compact⟩
  · intro X Y h B hb c ρ hρ hnear _
    obtain ⟨W,I,t,hsel,hi,ho,_,hW⟩ := select H h B hb hρ hnear ∅ (by simp)
    exact ⟨W,I,t,hsel,hW.refl,hi,ho⟩
  · intro X _ h B hb
    obtain ⟨hpos,_,hmax⟩ := bound H X h.2 B hb
    exact ⟨hpos,hmax⟩
  · intro X _ h B hb
    obtain ⟨ρ,hρ,hcof⟩ := cofinal H X h.2 B hb (G.floor B)
    refine ⟨ρ,hρ,fun W hw hnear => ?_⟩
    obtain ⟨R,hR⟩ := hcof W hw hnear
    exact ⟨R,fun i => (hR i).refl⟩

end BCHM.Graphs.Generic.Tree
end
