module

public import BCHM.Session5.MatrixChart
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

/-! Individual eventual lifting by clearing the charts of a finite
number of generators. One large coordinate exponent in each word
suffices. -/
@[expose] public noncomputable section
open scoped Classical
universe u v w
namespace BCHM.NR.Tile.Closed
variable {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Field F] [Algebra k F]
variable {M : Frame k F ι} {J K : Closed M} {a b : W} {x y : ι → F}

lemma Lifts.plus (hx : J.Lifts K a x) (hy : J.Lifts K a y) : J.Lifts K a (x+y) := by
  obtain ⟨u,hu,h⟩ := hx
  obtain ⟨v,hv,g⟩ := hy
  exact ⟨u+v,Submodule.add_mem _ hu hv,by rw [add_sub_add_comm];exact Submodule.add_mem _ h g⟩

lemma Lifts.smul (hx : J.Lifts K a x) (r : k) : J.Lifts K a (r • x) := by
  obtain ⟨u,hu,h⟩ := hx
  exact ⟨r • u,Submodule.smul_mem _ _ hu,by rw [← smul_sub]; exact Submodule.smul_mem _ _ h⟩

lemma Lifts.of_zero (h : x ∈ K.zero a) : J.Lifts K a x := ⟨0,by simp,by simpa⟩

lemma Lifts.mul (h : J.Lifts K a x) (v : ι → F) (hJ : v ∈ J.sections b) (hK : v ∈ K.sections b) :
    J.Lifts K (b+a) (v*x) := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨_,J.sectionMul hJ hu,by rw [← mul_sub];exact K.zeroMul hK h⟩

lemma Lifts.congr (h : J.Lifts K a x) (e : y-x ∈ K.zero a) : J.Lifts K a y := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,by simpa using Submodule.add_mem _ e h⟩

lemma pow_mem (J : Closed M) (i : ι) (n : ℕ) : M.X i ^ n ∈ J.sections (step n) := by
  have e : M.X i ^ n = fun _ => M.h i ^ n := by ext; simp [Frame.X]
  rw [e]
  exact J.constant fun _ => M.powers _ _ _

variable [Fintype ι]

lemma clearOne (J : Closed M) (hx : x ∈ K.sections a) (l : ι) :
    ∃ n, J.Lifts K (step n+a) (M.X l^n*x) := by
  choose n hn using fun i => show ∃ n, M.h l ^ n * (x l - x i) ∈ K.part (step n+a) i from hx.2 i l
  let m := Finset.univ.sup n
  have he (i) := K.raise (hn i) m (Finset.le_sup (f := n) (Finset.mem_univ _))
  have hv (i) : M.h l ^ m * x l ∈ M.ring (step m+a) i := by
    have h := K.sub _ _ (he i)
    rw [mul_sub] at h
    simpa using Submodule.add_mem _ h (M.mul (M.powers i l m) (hx.1 i))
  refine ⟨m,_,J.constant hv,K.zero_iff.mpr fun i => ?_⟩
  have h := Submodule.neg_mem _ (he i)
  rw [mul_sub,neg_sub] at h
  simpa [Frame.X] using h

def liftSpace (J K : Closed M) (a) (l : ι) (n : ℕ) : Submodule k (K.V a) where
  carrier := {u | ∃ x, ∃ hx : x ∈ K.sections a, K.cl hx = u ∧ J.Lifts K (step n+a) (M.X l^n*x)}
  zero_mem' := by
    refine ⟨0,Submodule.zero_mem _,(K.cl_zero _).mpr (Submodule.zero_mem _),?_⟩
    exact Lifts.of_zero (by simp)
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl,h⟩ ⟨y,hy,rfl,g⟩
    exact ⟨x+y,Submodule.add_mem _ hx hy,rfl,by rw [mul_add];exact h.plus g⟩
  smul_mem' := by
    rintro r _ ⟨x,hx,rfl,h⟩
    exact ⟨r • x,Submodule.smul_mem _ r hx,rfl,by rw [mul_smul_comm];exact h.smul r⟩

lemma clearAll (J : Closed M) (hc : K.HasFinite a) :
    ∃ n : ℕ, ∀ l, ∀ x ∈ K.sections a, J.Lifts K (step n+a) (M.X l^n*x) := by
  unfold HasFinite at hc
  have hm (l) : Monotone (liftSpace J K a l) := by
    apply monotone_nat_of_le_succ
    rintro n _ ⟨x,hx,rfl,h⟩
    refine ⟨x,hx,rfl,?_⟩
    rw [pow_succ',mul_assoc,Nat.add_comm,step_add,step_one,add_assoc]
    exact h.act l
  choose n hn using fun l => WellFoundedGT.monotone_chain_condition
    (show ℕ →o Submodule k (K.V a) from ⟨_,hm l⟩)
  let m := Finset.univ.sup n
  refine ⟨m,fun l x hx => ?_⟩
  have h : K.cl hx ∈ liftSpace J K a l m := by
    obtain ⟨r,hr⟩ := clearOne J hx l
    have h : K.cl hx ∈ liftSpace J K a l r := ⟨x,hx,rfl,hr⟩
    have hm' := Finset.le_sup (f := n) (Finset.mem_univ l)
    have e : liftSpace J K a l m = liftSpace J K a l (max m r) :=
      (hn l _ hm').symm.trans (hn l _ (hm'.trans (le_max_left _ _)))
    rw [e]
    exact hm l (le_max_right _ _) h
  obtain ⟨y,hy,e,hy'⟩ := h
  refine hy'.congr ?_
  rw [← mul_sub]
  exact K.zeroMul (pow_mem K l m) ((K.cl_eq _ _).mp e.symm)

def word (M : Frame k F ι) (e : ι → ℕ) : ι → F := ∏ i, M.X i ^ e i
def wt (e : ι → ℕ) : ℕ := ∑ i, e i

lemma word_mem (J : Closed M) (e : ι → ℕ) : word M e ∈ J.sections (step (wt e)) := by
  unfold word wt
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.prod_empty,step_zero]
    exact J.constant (M.one)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,step_add]
    exact J.sectionMul (pow_mem J i _) ih

lemma wt_add (e d : ι → ℕ) : wt (e+d) = wt e + wt d := by simp [wt,Finset.sum_add_distrib]
lemma word_add (M : Frame k F ι) (e d : ι → ℕ) : word M (e+d) = word M e * word M d := by
  simp [word,pow_add,Finset.prod_mul_distrib]

lemma surjAt (J : Closed M) (hc : K.HasFinite a)
    (hg : ∀ n, K.Generates (step n+a)) : ∃ m, J.Surjects K (step m+a) := by
  obtain ⟨n,hn⟩ := clearAll J hc
  let B := Fintype.card ι * n + 1
  have h (m : ℕ) (e : ι → ℕ) (he : wt e + m = B) (x) (hx : x ∈ K.sections (step m+a)) :
      J.Lifts K (step B+a) (word M e*x) := by
    induction m generalizing e x with
    | zero =>
      rw [step_zero,zero_add] at hx
      obtain ⟨l,hl⟩ : ∃ i, n ≤ e i := by
        by_contra! h
        have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).le)
        simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at this
        unfold wt B at he
        omega
      let d : ι → ℕ := Pi.single l n
      have hd : d ≤ e := by
        intro i
        by_cases h : i = l
        · subst i;simpa [d] using hl
        simp [d,h]
      have eq : e = (e-d)+d := funext fun i => (Nat.sub_add_cancel (hd i)).symm
      have hd' : wt d = n := by simp [d,wt,Pi.single_apply]
      have he' : B = wt (e-d)+n := by
        rw [← he,Nat.add_zero]
        exact (congrArg wt eq).trans ((wt_add _ _).trans (by rw [hd']))
      have hv : word M e = word M (e-d) * M.X l ^ n := by
        rw [← show word M d = M.X l ^ n by simp [d,word,Pi.single_apply],← word_add,← eq]
      rw [he',step_add,add_assoc,hv,mul_assoc]
      exact (hn l _ hx).mul _ (word_mem J _) (word_mem K _)
    | succ m ih =>
      rw [Nat.add_comm m,step_add,step_one,add_assoc] at hx
      obtain ⟨v,hv,eq⟩ := hg m _ hx
      have hv' (i) : J.Lifts K (step B+a) (word M e * (M.X i*v i)) := by
        have h' : wt (e + Pi.single i 1) + m = B := by
          rw [wt_add,show wt (Pi.single i 1) = 1 by simp [wt,Pi.single_apply]]
          omega
        have h := ih _ h' _ (hv i)
        rw [word_add,show word M (Pi.single i 1) = M.X i by simp [word,Pi.single_apply],mul_assoc] at h
        exact h
      have ht : J.Lifts K (step B+a) (word M e * ∑ i, M.X i*v i) := by
        rw [Finset.mul_sum]
        generalize (Finset.univ : Finset ι) = s
        induction s using Finset.induction_on with
        | empty => exact Lifts.of_zero (by simp)
        | @insert i s hi ih => rw [Finset.sum_insert hi];exact (hv' i).plus ih
      refine ht.congr ?_
      rw [← mul_sub,← he,Nat.add_comm m,step_add,step_add,step_one,add_assoc,add_assoc]
      exact K.zeroMul (word_mem K e) eq
  refine ⟨B,fun x hx => ?_⟩
  simpa [word] using h B 0 (by simp [wt]) x hx

end BCHM.NR.Tile.Closed
end

/-! Passage through a short exact sequence. Uniform lifting follows
by descending the individual bounds with the two-term relation. -/
@[expose] public noncomputable section
open scoped Classical
universe u v w
namespace BCHM.NR.Tile.Closed
variable {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Field F] [Algebra k F] [Fintype ι]
variable {M : Frame k F ι} {J K : Closed M} {a b : W} {f : ι → F}

structure Stable (J : Closed M) : Prop where
  finite : ∀ a, J.HasFinite a
  bound : ∀ m : ℤ, ∃ B : ℤ, ∀ j, J.dim (m,j) ≤ B
  eventual : ∃ r : ℤ, ∀ a : W, r ≤ a.1 →
    J.dim a = J.dim (a.1,0) ∧ J.Generates a ∧ J.Relations a

lemma Stable.same (h : J.Stable) :
    ∃ r : ℤ, ∀ a b : W, r ≤ a.1 → a.1 = b.1 → J.dim a = J.dim b := by
  obtain ⟨r,hr⟩ := h.eventual
  refine ⟨r,fun a b ha e => ?_⟩
  rw [(hr a ha).1,(hr b (e ▸ ha)).1,e]

lemma Stable.surjLater (h : K.Stable) (J : Closed M) (a : W) :
    ∃ n, J.Surjects K (step n+a) := by
  obtain ⟨r,hr⟩ := h.eventual
  let m := (r-a.1).toNat
  obtain ⟨n,hn⟩ := surjAt J (h.finite (step m+a)) (fun n =>
    (hr _ (by simp only [step,Prod.fst_add,m];omega)).2.1)
  exact ⟨n+m,by rw [step_add,add_assoc];exact hn⟩

lemma uniformLift (hf : f ∈ J.sections a) (hk : (kernel hf).Stable) (ht : (cut hf).Stable) :
    ∃ r : ℤ, ∀ b : W, r ≤ b.1 → J.Surjects (cut hf) b := by
  obtain ⟨r,hr⟩ := hk.eventual
  refine ⟨r+a.1,fun b hb => ?_⟩
  obtain ⟨n,hn⟩ := ht.surjLater J b
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    rw [Nat.add_comm,step_add,step_one,add_assoc] at hn
    let d := step n+b-a
    have e : step n+b = a+d := by unfold d; abel
    have h := (hr (H+d) (by simp only [H,d,step,Prod.fst_sub,Prod.fst_add];omega)).2.2
    rw [e] at hn ⊢
    exact fun u hu => liftDown hf h hu (fun i => hn _ ((cut hf).act i hu))

lemma genExtension (hf : f ∈ J.sections a)
    (hg : (kernel hf).Generates b) (ht : (cut hf).Generates (a+b))
    (hs : J.Surjects (cut hf) (a+b)) : J.Generates (a+b) := by
  intro u hu
  obtain ⟨v,hv,h⟩ := ht _ (sectionLE (toCut hf) hu)
  choose w hw e using fun i => hs _ (hv i)
  have h₁ : u - ∑ i, M.X i*w i ∈ (cut hf).zero (H+(a+b)) := by
    have e' : (∑ i, M.X i*v i) - ∑ i, M.X i*w i ∈ (cut hf).zero (H+(a+b)) := by
      rw [← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun i _ => by rw [← mul_sub]; exact (cut hf).actZero i (e i)
    simpa using Submodule.add_mem _ h e'
  have h₂ := Submodule.sub_mem _ hu (Submodule.sum_mem _ (t := Finset.univ)
    (fun i _ => J.act i (hw i)))
  rw [add_left_comm H a] at h₁ h₂
  obtain ⟨z,hz,h₃⟩ := factor hf h₂ h₁
  obtain ⟨q,hq,h₄⟩ := hg z hz
  refine ⟨fun i => w i + f*q i,fun i => Submodule.add_mem _ (hw i) (multiply hf (hq i)),?_⟩
  have h₅ := (kernelZero hf (Submodule.sub_mem _ hz
    (Submodule.sum_mem _ (fun i _ => (kernel hf).act i (hq i))))).mpr h₄
  have h₆ := Submodule.add_mem _ h₃ h₅
  rw [add_left_comm a H,mul_sub,sub_add_sub_cancel] at h₆
  simp_rw [mul_add,mul_left_comm (M.X _) f]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← sub_sub]
  exact h₆

set_option maxHeartbeats 900000 in
lemma relExtension (hf : f ∈ J.sections a)
    (hg : (kernel hf).Relations b) (ht : (cut hf).Relations (a+b))
    (hs : J.Surjects (cut hf) (a+b)) : J.Relations (a+b) := by
  intro u hu
  obtain ⟨v,hv,h⟩ := ht u ⟨fun i l => sectionLE (toCut hf) (hu.1 i l),
    fun i l r => zeroLE (toCut hf) (hu.2 i l r)⟩
  choose w hw e using fun i => hs _ (hv i)
  let d (i l) := u i l - (M.X i * w l - M.X l * w i)
  have h₁ (i l) : d i l ∈ (cut hf).zero (a+(H+b)) := by
    rw [add_left_comm a H]
    have h' := Submodule.add_mem _ (h i l) (Submodule.sub_mem _
      ((cut hf).actZero i (e l)) ((cut hf).actZero l (e i)))
    unfold d
    convert h' using 1
    ring
  have h₂ (i l) : d i l ∈ J.sections (a+(H+b)) := by
    rw [add_left_comm a H]
    exact Submodule.sub_mem _ (hu.1 i l) (Submodule.sub_mem _ (J.act i (hw l)) (J.act l (hw i)))
  choose p hp ep using fun i l => factor hf (h₂ i l) (h₁ i l)
  have h₃ : (kernel hf).Cycle b p := by
    refine ⟨hp,fun i l r => ?_⟩
    apply (kernelZero hf (Submodule.add_mem _ (Submodule.sub_mem _
      ((kernel hf).act i (hp l r)) ((kernel hf).act l (hp i r)))
      ((kernel hf).act r (hp i l)))).mp
    have hp' := Submodule.add_mem _ (Submodule.sub_mem _ (J.actZero i (ep l r))
      (J.actZero l (ep i r))) (J.actZero r (ep i l))
    rw [add_left_comm a H] at hp'
    have h' := Submodule.sub_mem _ (hu.2 i l r) hp'
    rw [add_left_comm a H,add_left_comm a H]
    unfold d at h'
    convert h' using 1
    ring
  obtain ⟨q,hq,eq⟩ := hg p h₃
  refine ⟨fun i => w i + f*q i,fun i => Submodule.add_mem _ (hw i) (multiply hf (hq i)),fun i l => ?_⟩
  have h₄ := (kernelZero hf (Submodule.sub_mem _ (hp i l)
    (Submodule.sub_mem _ ((kernel hf).act i (hq l)) ((kernel hf).act l (hq i))))).mpr (eq i l)
  have h₅ := Submodule.add_mem _ (ep i l) h₄
  rw [add_left_comm a H] at h₅
  unfold d at h₅
  convert h₅ using 1
  ring

lemma extension (hf : f ∈ J.sections a) (hk : (kernel hf).Stable)
    (ht : (cut hf).Stable) : J.Stable := by
  obtain ⟨r,hr⟩ := uniformLift hf hk ht
  obtain ⟨s,hs⟩ := hk.eventual
  obtain ⟨t,ht'⟩ := ht.eventual
  have h (b) := counts hf (hk.finite b) (ht.finite _)
  have he (w : W) : a+(w-a) = w := by abel
  have eq (w : W) (hw : r ≤ w.1) :
      J.dim w - (kernel hf).dim (w-a) = (cut hf).dim w := by
    have e := (h (w-a)).2
    rw [he] at e
    exact e.mpr (hr w hw)
  refine ⟨fun w => ?_,fun m => ?_,max r (max (s+a.1) t),fun w hw => ?_⟩
  · simpa only [he] using finiteMid hf (hk.finite (w-a)) (ht.finite _)
  · obtain ⟨A,hA⟩ := hk.bound (m-a.1)
    obtain ⟨B,hB⟩ := ht.bound m
    refine ⟨A+B,fun j => ?_⟩
    have g := (h ((m,j)-a)).1
    rw [he] at g
    have hk : (kernel hf).dim ((m,j)-a) ≤ A := hA (j-a.2)
    have hl := hB j
    omega
  · have h₁ : r ≤ w.1 := by omega
    have h₂ : t ≤ w.1 := by omega
    have h₃ : s ≤ (w-a).1 := by rw [Prod.fst_sub];omega
    have g := hs _ h₃
    have q := ht' _ h₂
    refine ⟨?_,?_⟩
    · have e := eq w h₁
      have e' := eq (w.1,0) h₁
      have hn : (kernel hf).dim (w-a) = (kernel hf).dim ((w.1,0)-a) :=
        g.1.trans (hs _ (show s ≤ ((w.1,0)-a).1 from h₃)).1.symm
      rw [hn,q.1] at e
      omega
    · have hg := hr w h₁
      rw [← he w] at hg q ⊢
      exact ⟨genExtension hf g.2.1 q.2.1 hg,relExtension hf g.2.2 q.2.2 hg⟩

end BCHM.NR.Tile.Closed
end

/-! The integral step of chart induction. Every nonzero homogeneous
section is a nonzerodivisor and hence gives a divisor sequence. -/
@[expose] public noncomputable section
open scoped Classical
universe u v w
namespace BCHM.NR.Tile.Closed
variable {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Field F] [Algebra k F]
variable {M : Frame k F ι} {J K : Closed M} {a b : W} {x f u : ι → F}

def Domain (J : Closed M) : Prop :=
  ∀ (a : W) (f : ι → F) (hf : f ∈ J.sections a), f ∉ J.zero a → kernel hf = J

lemma eq_of_affine (h : J.affine = K.affine) : J = K := by
  have he : J.part = K.part :=
    funext fun a => funext fun i => le_antisymm (affine_le.mp h.le _ _) (affine_le.mp h.ge _ _)
  cases J
  cases K
  congr

lemma cut_strict (hf : f ∈ J.sections a) (hn : f ∉ J.zero a) :
    J.affine < (cut hf).affine := by
  apply lt_of_le_not_ge (affine_le.mpr (toCut hf))
  intro h
  apply hn
  apply J.zero_iff.mpr
  intro i
  apply affine_le.mp h a i
  exact ⟨1,by rw [sub_self];exact M.one i,by simp⟩

lemma Domain.cancel (hd : J.Domain) (hf : f ∈ J.sections a) (hn : f ∉ J.zero a)
    (hx : x ∈ J.sections b) (h : f*x ∈ J.zero (a+b)) : x ∈ J.zero b := by
  have hx' : x ∈ (kernel hf).sections b := sectionLE (toKernel hf) hx
  have hg := (kernelZero hf hx').mp h
  rwa [hd a f hf hn] at hg

lemma Domain.mul (hd : J.Domain) (hf : f ∈ J.sections a) (hn : f ∉ J.zero a)
    (hx : x ∈ J.sections b) (hg : x ∉ J.zero b) : f*x ∉ J.zero (a+b) :=
  fun h => hg (hd.cancel hf hn hx h)

lemma Domain.factor (hd : J.Domain) (hf : f ∈ J.sections a) (hn : f ∉ J.zero a)
    (hx : x ∈ J.sections (a+b)) (h : x ∈ (cut hf).zero (a+b)) :
    ∃ v ∈ J.sections b, x-f*v ∈ J.zero (a+b) := by
  have e := Closed.factor hf hx h
  rwa [hd a f hf hn] at e

lemma Domain.finiteMid (hd : J.Domain) (hf : f ∈ J.sections a) (hn : f ∉ J.zero a)
    (h : J.HasFinite b) (g : (cut hf).HasFinite (a+b)) : J.HasFinite (a+b) :=
  Closed.finiteMid hf (by rw [hd a f hf hn];exact h) g

lemma Domain.counts (hd : J.Domain) (hf : f ∈ J.sections a) (hn : f ∉ J.zero a)
    (h : J.HasFinite b) (g : (cut hf).HasFinite (a+b)) :
    J.dim (a+b) - J.dim b ≤ (cut hf).dim (a+b) ∧
    (J.dim (a+b) - J.dim b = (cut hf).dim (a+b) ↔ J.Surjects (cut hf) (a+b)) := by
  have e := Closed.counts hf (by rw [hd a f hf hn];exact h) g
  rwa [hd a f hf hn] at e

variable [Fintype ι]

lemma Domain.gen (hd : J.Domain) {l : ι} (hn : M.X l ∉ J.zero H)
    (hg : (cut (J.coord l)).Generates a) (hs : J.Surjects (cut (J.coord l)) a) :
    J.Generates a := by
  intro u hu
  let h := J.coord l
  obtain ⟨v,hv,e⟩ := hg _ (sectionLE (toCut h) hu)
  choose z hz he using fun i => hs _ (hv i)
  have h₁ := Submodule.sub_mem _ hu
    (Submodule.sum_mem _ (t := Finset.univ) (fun i _ => J.act i (hz i)))
  have h₂ : u - ∑ i, M.X i*z i ∈ (cut h).zero (H+a) := by
    have e' : (∑ i, M.X i*v i) - ∑ i, M.X i*z i ∈ (cut h).zero (H+a) := by
      rw [← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun i _ => by rw [← mul_sub]; exact (cut h).actZero i (he i)
    simpa using Submodule.add_mem _ e e'
  obtain ⟨q,hq,hq'⟩ := hd.factor h hn h₁ h₂
  refine ⟨fun i => z i + if i = l then q else 0,fun i => Submodule.add_mem _ (hz i) ?_,?_⟩
  · by_cases h : i = l <;> simp [h,hq]
  · simp only [mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true,← sub_sub]
    exact hq'

lemma Domain.rel (hd : J.Domain) {l : ι} (hn : M.X l ∉ J.zero H)
    (hs : J.Surjects (cut (J.coord l)) a) : J.Relations a := by
  intro u hu
  let h := J.coord l
  obtain ⟨q,hq,e⟩ := (cut h).glue (fun i => u l i)
    (fun i => sectionLE (toCut h) (hu.1 l i)) (fun i r => by
      have h' := zeroLE (toCut h) (hu.2 l i r)
      have hk := cutMul h (sectionLE (toKernel h) (hu.1 i r))
      have hu := Submodule.sub_mem _ hk h'
      convert hu using 1
      change _ = M.X l * _ - (M.X l * _ - _ + _)
      abel)
  obtain ⟨p,hp,ep⟩ := hs q hq
  have h₁ (i) : u l i - M.X i*p ∈ (cut h).zero (H+a) := by
    have h' := Submodule.add_mem _ (e i) ((cut h).actZero i ep)
    rwa [mul_sub,sub_add_sub_cancel] at h'
  choose v hv ev using fun i => hd.factor h hn
    (Submodule.sub_mem _ (hu.1 l i) (J.act i hp)) (h₁ i)
  refine ⟨v,hv,fun i r => ?_⟩
  apply hd.cancel h hn (Submodule.sub_mem _ (hu.1 i r)
    (Submodule.sub_mem _ (J.act i (hv r)) (J.act r (hv i))))
  have h' := Submodule.add_mem _ (hu.2 l i r) (Submodule.sub_mem _
    (J.actZero i (ev r)) (J.actZero r (ev i)))
  change M.X l * _ ∈ _
  convert h' using 1
  change _ = _ + (_ * (_ - _ - M.X l * _) - _ * (_ - _ - M.X l * _))
  ring

end BCHM.NR.Tile.Closed
end

/-! Stabilization when negative rows have no nonzero sections.
The two directions compare the same row in adjacent columns. -/
@[expose] public noncomputable section
open scoped Classical
universe u v w
namespace BCHM.NR.Tile.Closed
variable {k : Type u} {F : Type v} {ι : Type w}
    [Field k] [Field F] [Algebra k F] [Fintype ι]
variable {M : Frame k F ι} {J K : Closed M} {a : W}

lemma vanished (h : J.sections a ≤ J.zero a) : J.HasFinite a ∧ J.dim a = 0 := by
  have h₁ (x : J.V a) : x = 0 := by
    obtain ⟨_,hx,rfl⟩ := J.rep x
    exact (J.cl_zero hx).mpr (h hx)
  have : Subsingleton (J.V a) := ⟨fun x y => (h₁ x).trans (h₁ y).symm⟩
  exact ⟨inferInstanceAs (Module.Finite k (J.V a)),by simp [dim,Module.finrank_zero_of_subsingleton]⟩

lemma Stable.surjects (h : K.Stable) (J : Closed M) (j : ℤ) :
    ∃ r, ∀ m : ℤ, r ≤ m → J.Surjects K (m,j) := by
  obtain ⟨r,hr⟩ := h.eventual
  obtain ⟨n,hn⟩ := h.surjLater J (r,j)
  refine ⟨(n:ℤ)+r,fun m hm => ?_⟩
  induction m,hm using Int.leInduction with
  | base => simpa [step] using hn
  | succ m hm ih =>
    rw [add_comm m 1]
    simpa [H] using ih.next (hr (m,j) (show r ≤ m by omega)).2.1

theorem rowBound (hd : J.Domain) {l : ι} (hn : M.X l ∉ J.zero H)
    (hv : ∀ a : W, a.1 < 0 → J.sections a ≤ J.zero a)
    (ht : (cut (J.coord l)).Stable) (m : ℤ) :
    ∃ B, ∀ j, J.HasFinite (m,j) ∧ J.dim (m,j) ≤ B := by
  have neg (n : ℤ) (h : n < 0) : ∃ B, ∀ j, J.HasFinite (n,j) ∧ J.dim (n,j) ≤ B := by
    exact ⟨0,fun j => (vanished (hv (n,j) h)).imp_right Eq.le⟩
  by_cases hm : -1 ≤ m
  · induction m,hm using Int.leInduction with
    | base => exact neg _ (by decide)
    | succ m hm ih =>
      obtain ⟨B,hB⟩ := ih
      obtain ⟨A,hA⟩ := ht.bound (1+m)
      rw [add_comm m 1]
      refine ⟨A+B,fun j => ⟨?_,?_⟩⟩
      · simpa [H] using hd.finiteMid (J.coord l) hn (hB j).1 (ht.finite _)
      · have h : J.dim (1+m,j) - J.dim (m,j) ≤ (cut (J.coord l)).dim (1+m,j) :=
          by simpa [H] using (hd.counts (J.coord l) hn (hB j).1 (ht.finite _)).1
        have h₁ := hA j
        have h₂ := (hB j).2
        omega
  · exact neg _ (by omega)

theorem rowNumbers (a b c : ℤ → ℤ → ℤ) (T R : ℤ → ℤ → Prop)
    (hb : ∀ m, ∃ B, ∀ j, a m j ≤ B)
    (cnt : ∀ m j, a (m+1) j - a m j ≤ b (m+1) j ∧
      (a (m+1) j - a m j = b (m+1) j ↔ T (m+1) j))
    (cnt' : ∀ m j, a (m+1) (j+1) - a m j = c (m+1) (j+1) ↔ R (m+1) (j+1))
    (r s : ℤ) (hr : ∀ m ≥ r, ∀ j, b m j = b m 0 ∧ (T m j → T (m+1) j))
    (hs : ∀ m ≥ s, ∀ j, c m j = c m 0)
    (ht : ∀ j, ∃ n, ∀ m ≥ n, T m j) (hg : ∀ j, ∃ n, ∀ m ≥ n, R m j) :
    ∃ N, ∀ m ≥ N, ∀ j, T m j ∧ a m j = a m 0 := by
  obtain ⟨N,hN⟩ := stabilize a (fun m => b (m+1) 0) (fun m => c (m+1) 0) hb
    (by
      intro j
      obtain ⟨n,hn⟩ := ht j
      obtain ⟨d,hd⟩ := hg (j+1)
      refine ⟨max (max r s) (max n d),fun m hm => ?_⟩
      have h₁ := (cnt m j).2.mpr (hn _ (by omega))
      have h₂ := (cnt' m j).mpr (hd _ (by omega))
      exact ⟨h₁.trans (hr _ (by omega) _).1,h₂.trans (hs _ (by omega) _)⟩)
    (by
      refine ⟨r,fun m hm j => ⟨(cnt m j).1.trans_eq (hr _ (by omega) _).1,fun he => ?_⟩⟩
      have h := (cnt m j).2.mp (he.trans (hr _ (by omega) _).1.symm)
      have h' := (hr _ (by omega) _).2 h
      have e := ((cnt (m+1) j).2.mpr h').trans (hr _ (by omega) _).1
      simpa only [show m+1+1 = m+2 by omega] using e)
  refine ⟨max (N+1) r,fun m hm j => ⟨?_,(hN m (by omega) j).2⟩⟩
  have h := (hN (m-1) (by omega) j).1
  have e := (cnt (m-1) j).2
  rw [sub_add_cancel] at h e
  exact e.mp (h.trans (hr _ (by omega) _).1.symm)

set_option maxHeartbeats 500000 in
theorem rowStable (hd : J.Domain) {l : ι} (hn : M.X l ∉ J.zero H)
    (hv : ∀ a : W, a.1 < 0 → J.sections a ≤ J.zero a)
    (ht : (cut (J.coord l)).Stable)
    {f : ι → F} (hf : f ∈ J.sections (1,1)) (hfn : f ∉ J.zero (1,1))
    (hg : (cut hf).Stable) : J.Stable := by
  choose B hB using rowBound hd hn hv ht
  have fin (a : W) : J.HasFinite a := (hB a.1 a.2).1
  have cnt (m j : ℤ) :
      J.dim (m+1,j) - J.dim (m,j) ≤ (cut (J.coord l)).dim (m+1,j) ∧
      (J.dim (m+1,j) - J.dim (m,j) = (cut (J.coord l)).dim (m+1,j) ↔
        J.Surjects (cut (J.coord l)) (m+1,j)) := by
    have h := hd.counts (J.coord l) hn (fin (m,j)) (ht.finite _)
    rw [show H + ((m,j) : W) = (m+1,j) by simp [H,add_comm]] at h
    exact h
  have cnt' (m j : ℤ) :
      J.dim (m+1,j+1) - J.dim (m,j) = (cut hf).dim (m+1,j+1) ↔
        J.Surjects (cut hf) (m+1,j+1) := by
    have h := (hd.counts hf hfn (fin (m,j)) (hg.finite _)).2
    rw [show ((1,1) : W) + (m,j) = (m+1,j+1) by simp [add_comm]] at h
    exact h
  obtain ⟨r,hr⟩ := ht.eventual
  obtain ⟨s,hs⟩ := hg.eventual
  let T := cut (J.coord l)
  let R := cut hf
  have first (m : ℤ) (hm : r ≤ m) (j : ℤ) :
      T.dim (m,j) = T.dim (m,0) ∧ (J.Surjects T (m,j) → J.Surjects T (m+1,j)) := by
    refine ⟨(hr (m,j) hm).1,fun h => ?_⟩
    have u := h.next (hr (m,j) hm).2.1
    rwa [show H + ((m,j) : W) = (m+1,j) by simp [H,add_comm]] at u
  have second (m : ℤ) (hm : s ≤ m) (j : ℤ) : R.dim (m,j) = R.dim (m,0) :=
    (hs (m,j) hm).1
  have bound (m : ℤ) : ∃ C, ∀ j, J.dim (m,j) ≤ C := ⟨B m,fun j => (hB m j).2⟩
  obtain ⟨N,hN⟩ := rowNumbers (fun m j => J.dim (m,j)) (fun m j => T.dim (m,j))
    (fun m j => R.dim (m,j)) (fun m j => J.Surjects T (m,j))
    (fun m j => J.Surjects R (m,j)) bound cnt cnt' r s first second
    (ht.surjects J) (hg.surjects J)
  refine ⟨fin,bound,max N r,?_⟩
  rintro ⟨m,j⟩ (hm : max N r ≤ m)
  obtain ⟨h,e⟩ := hN m (le_trans (le_max_left _ _) hm) j
  have gen := (hr (m,j) (le_trans (le_max_right _ _) hm)).2.1
  exact ⟨e,hd.gen hn gen h,hd.rel hn h⟩

end BCHM.NR.Tile.Closed
end
