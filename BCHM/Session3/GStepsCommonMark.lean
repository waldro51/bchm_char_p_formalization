module

public import BCHM.Session3.GStepsOpenGraph

/-!
# Comparing marked cuts over one common open

Fix a finite segment. Restrict every lifted cut in that segment over
the same open. Keeping the transforms of arbitrary Weil divisors, in
addition to those of the two prescribed classes, allows one to compare
different ample perturbations on different such segments.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session3 SmallModels
variable {k : Type u} [Field k] [IsAlgClosed k]
    {U W V : Variety k} {f : W.S ⟶ U.S}

structure Sequence (f : W.S ⟶ U.S) where
  z : U.S
  B : ℕ → Variety k
  j : ∀ i, (B i).S ⟶ W.S
  op : ∀ i, IsOpenImmersion (j i)
  overK : ∀ i, j i ≫ W.toSpec = (B i).toSpec
  opens : ∀ i, ∃ O : U.S.Opens, z ∈ O ∧ f ⁻¹' (O : Set U.S) ⊆ Set.range (j i)
  S : ∀ i, CutModel (B i)
  T : ∀ i, CutModel (B i)
  point : ∀ i, ∃ x, ((S i).π ≫ j i ≫ f) x ⤳ z
  u : ∀ i, (B (i+1)).S ⟶ (B i).S
  base : ∀ i, u i ≫ j i = j (i+1)
  isOpen : ∀ i, IsOpenImmersion (u i)
  part : ∀ i, Portion (T i) (S (i+1)) (u i)
  changes : ℕ → Prop
  step : ∀ i, Active (j i ≫ f) z (S i) (T i) (changes i)

namespace Sequence
attribute [local instance] op isOpen Portion.op
variable (D : Sequence f)

theorem keeps (i : ℕ) (x : W.S) (h : f x ⤳ D.z) : x ∈ Set.range (D.j i) := by
  obtain ⟨O,ho,hs⟩ := D.opens i
  exact hs (h.mem_open O.isOpen ho)

/-- Strict transform with the specified marking, then restriction. -/
def trace (A : Divisor (D.S 0).X) (i : ℕ) : Divisor (D.S i).X :=
  Nat.rec (motive := fun i => Divisor (D.S i).X) A (fun n G =>
    Open.divisor (D.part n).i
      (transformUnique (D.S n).normal (D.step n).l.mark G).exists.choose) i

structure Base (D : Sequence f) (V : Variety k) where
  e : V.S ⟶ W.S
  op : IsOpenImmersion e
  overK : e ≫ W.toSpec = V.toSpec
  keeps : ∀ x, f x ⤳ D.z → x ∈ Set.range e
  A : CutModel V
  i : V.S ⟶ (D.B 0).S
  base : i ≫ D.j 0 = e
  source : Portion (D.S 0) A i

attribute [local instance] Base.op
variable {D} {L : Base D V}

structure At (L : Base D V) (i : ℕ) where
  R : CutModel V
  v : V.S ⟶ (D.B i).S
  base : v ≫ D.j i = L.e
  part : Portion (D.S i) R v
  p : Link L.A R
  mark : ∀ G, SameTransform p.a p.b (Open.divisor L.source.i G) (Open.divisor part.i (D.trace G i))

theorem Base.open_lift {i : ℕ} {v : V.S ⟶ (D.B i).S} (he : v ≫ D.j i = L.e) :
    IsOpenImmersion v := by
  have : IsOpenImmersion (v ≫ D.j i) := by rw [he]; exact L.op
  exact IsOpenImmersion.of_comp v (D.j i)

theorem Base.keeps_lift {i : ℕ} {v : V.S ⟶ (D.B i).S} (he : v ≫ D.j i = L.e)
    (x : (D.B i).S) (hx : (D.j i ≫ f) x ⤳ D.z) : x ∈ Set.range v := by
  obtain ⟨y,hy⟩ := L.keeps _ hx
  exact ⟨y,(D.j i).isOpenEmbedding.injective
    ((congrArg (fun m : V.S ⟶ W.S => m y) he).trans hy)⟩

def Base.first (L : Base D V) : At L 0 where
  R := L.A
  v := L.i
  base := L.base
  part := L.source
  p := Link.refl L.A
  mark G _ P Q hp hq :=
    congrArg (Open.divisor L.source.i G) (Subtype.ext (hq.symm.trans hp) : Q = P)

variable {i j : ℕ}

theorem At.next (s : At L i) (h : Set.range L.e ⊆ Set.range (D.j (i+1))) :
    ∃ t : At L (i+1), Decreases s.p.mark t.p.mark s.R.D t.R.D (D.changes i) := by
  let v := IsOpenImmersion.lift (D.j (i+1)) L.e h
  have hv : v ≫ D.j (i+1) = L.e := IsOpenImmersion.lift_fac _ _ _
  have := Base.open_lift hv
  have hk : v ≫ (D.B (i+1)).toSpec = V.toSpec := by
    rw [← D.overK,← Category.assoc,hv,L.overK]
  obtain ⟨x,hx⟩ := D.point (i+1)
  obtain ⟨R,⟨r⟩⟩ := Portion.exists (D.S (i+1)) v hk ⟨x,Base.keeps_lift hv _ hx⟩
  have he : v ≫ D.u i = s.v := by
    apply (cancel_mono (D.j i)).mp
    rw [Category.assoc,D.base,hv,s.base]
  let b := (D.part i).trans r he
  have := Base.open_lift s.base
  obtain ⟨l,hl,tr⟩ := (D.step i).restrict s.part b (Base.keeps_lift s.base)
  obtain ⟨q,hq,tr'⟩ := s.p.extend_all l hl
  have hq' (G : Divisor (D.S 0).X) :
      SameTransform q.a q.b (Open.divisor L.source.i G) (Open.divisor r.i (D.trace G (i+1))) := by
    let F := (transformUnique (D.S i).normal (D.step i).l.mark (D.trace G i)).exists
    have heq : Open.divisor r.i (D.trace G (i+1)) = Open.divisor b.i F.choose := by
      ext P
      change F.choose (Open.prime (D.part i).i (Open.prime r.i P)) =
        F.choose (Open.prime (r.i ≫ (D.part i).i) P)
      rw [Open.prime_comp]
    rw [heq]
    exact tr' _ _ _ (s.mark G) (tr _ _ F.choose_spec)
  exact ⟨⟨R,v,hv,r,q,hq'⟩,hq⟩

theorem exists_at (h : ∀ m ≤ i, Set.range L.e ⊆ Set.range (D.j m)) :
    Nonempty (At L i) := by
  induction i with
  | zero => exact ⟨L.first⟩
  | succ i ih =>
    obtain ⟨s⟩ := ih (fun m hm => h m (Nat.le_succ_of_le hm))
    exact ⟨(s.next (h _ le_rfl)).choose⟩

theorem At.later (s : At L i) (hij : i < j)
    (h : ∀ m ≤ j, Set.range L.e ⊆ Set.range (D.j m)) :
    ∃ t : At L j, Decreases s.p.mark t.p.mark s.R.D t.R.D (D.changes i) := by
  change i+1 ≤ j at hij
  induction j,hij using Nat.le_induction with
  | base => exact s.next (h _ le_rfl)
  | succ j hj ih =>
    obtain ⟨t,ht⟩ := ih (fun m hm => h m (Nat.le_succ_of_le hm))
    obtain ⟨r,hr⟩ := t.next (h _ le_rfl)
    exact ⟨r,Decreases.trans s.R.fac t.R.fac r.R.fac ht hr⟩

theorem At.differs (s : At L i) (t : At L j) (hi : D.changes i)
    (h : Decreases s.p.mark t.p.mark s.R.D t.R.D (D.changes i)) :
    Differs L.A.D s.p.mark t.p.mark := by
  obtain ⟨W,a,b,hw,he,M,N,hm,hn,_,hne⟩ := h
  exact ⟨W,a,b,hw,he,s.R.D,t.R.D,M,N,s.p.adj,t.p.adj,hm,hn,hne hi⟩

end Sequence
end BCHM.Graphs.Cuts
end
