module

public import BCHM.Session5.DesWeightedIndex
public import BCHM.Session5.DesCompact
public import BCHM.Session5.SteinBase
public import BCHM.Session5.TrivialClosed
import BCHM.Session1.LayerStrict
import BCHM.Session4.DirRepresentative
import BCHM.Session5.DesMargin
import Mathlib.Tactic.Positivity

/-! The strict index test also works for a real ample polarization. One
integral summand gives the perturbation directions. Keeping the other
summands positive in the same finite cone gives the full test. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module Stacks.HProjective
open scoped Classical Pointwise Topology
universe u
namespace BCHM.NV.Increment.Fibre
open Session1 Session1.Loss Session1.Degree Session1.Brunn
attribute [local instance] Variety.scalars stalkScalar residueScalar
variable {k : Type u} [Field k] {X : Variety k} {H D : Divisor X} {n : ℕ}

/-- Keep the full-dimensional direction cone for the first integral summand.
Append positive multiples of all the remaining ample summands. -/
lemma realDirection (hx : IsNormal X.S) (hh : AbsAmple H) (hd : RCartier D)
    (P : Divisor X → Prop)
    (hp : ∀ A, AmpleCartier (U := specBase k) X.toSpec A → ∃ m : ℕ, 0 < m ∧ P (m • A)) :
    ∃ (r : ℕ) (E : Fin (r+1) → Divisor X) (u v : Fin (r+1) → ℝ),
      (∀ i, P (E i)) ∧ (∀ i, 0 < u i) ∧ mix E u = H ∧ mix E v = D := by
  obtain ⟨n,c,B,hb,rfl⟩ := ample_at_point X.toSpec (specIso k) hh
  obtain ⟨r,E,u,v,he,hu,hU,hV⟩ := ample_direction hx (specIso k)
    (H := B 0) ⟨(hb 0).2.1,ampleOfCartier (hb 0).2⟩ hd P hp
  choose m hm hP using fun i : Fin n => hp _ (hb i.succ).2
  let B' (i : Fin n) := m i • B i.succ
  let c' (i : Fin n) := c i.succ / m i
  refine ⟨n+r,Fin.append (m := n) (n := r+1) B' E, Fin.append (m := n) (n := r+1) c' (c 0 • u),Fin.append (m := n) (n := r+1) (fun _ => 0) v,?_,?_,?_,?_⟩
  · intro i
    induction i using Fin.addCases (m := n) (n := r+1) with
    | left j => simpa only [Fin.append_left] using hP j
    | right j => simpa only [Fin.append_right] using he j
  · intro i
    induction i using Fin.addCases (m := n) (n := r+1) with
    | left j => simpa only [Fin.append_left] using div_pos (hb j.succ).1 (show (0:ℝ) < m j by exact_mod_cast hm j)
    | right j => simpa only [Fin.append_right,Pi.smul_apply,smul_eq_mul] using mul_pos (hb 0).1 (hu j)
  · change mix (r := n+(r+1)) (Fin.append B' E) (Fin.append c' (c 0 • u)) = _
    unfold mix
    rw [Fin.sum_univ_add (a := n) (b := r+1),Fin.sum_univ_succ (n := n),add_comm]
    simp only [Fin.append_left,Fin.append_right,Pi.smul_apply,smul_eq_mul]
    congr 1
    · rw [← hU]
      simp only [mix,Finset.smul_sum,smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold c' B'
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_mul_cancel₀ _ (by exact_mod_cast (hm i).ne')]
  change mix (r := n+(r+1)) (Fin.append B' E) (Fin.append (fun _ => 0) v) = _
  unfold mix
  rw [Fin.sum_univ_add (a := n) (b := r+1)]
  simpa only [mix,Fin.append_left,Fin.append_right,zero_smul,Finset.sum_const_zero,zero_add] using hV

variable [IsAlgClosed k]

lemma posReal (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) (hh : AbsAmple H) : 0 < diag I.value H := by
  obtain ⟨M,hm⟩ := polarizedExists hx hp
  have hπ := overSpec X hp
  have hu := specIso k
  have hi := normalized hx hp I
  obtain ⟨ε,hε,he⟩ := ampleOpen _ hπ hx H M (ample_at_point _ hu hh) (realCartier hm.1)
  obtain ⟨t,ht,ht'⟩ := exists_between hε
  let A := t • M
  let B := H + (-t) • M
  have heq : A+B = H := by simp [A,B,add_left_comm]
  have hA : AbsNef A := absNef hx ⟨_,_,hu,hπ,scalePositive hm.2 ht⟩
  have hB : AbsNef B := absNef hx ⟨_,_,hu,hπ,he _ (by rw [abs_neg,abs_of_pos ht];exact ht')⟩
  have hH := absNef hx hh
  have h₁ : 0 < diag I.value M := by
    unfold diag
    rw [hi.diagonal _ hm]
    exact mul_pos (by positivity) (volume_spec hx hu hπ I.dimension hm).1
  have h₂ : 0 < q I A A := by
    have eq : Fin.cons A (fun _ : Fin n => A) = fun _ => A := by
      funext i; exact Fin.cases (by simp) (fun j => by simp) i
    rw [q,eq,show A = t • M from rfl,scaleTop I (realCartier hm.1)]
    exact mul_pos (pow_pos ht _) h₁
  have h₃ := monoNef hx hp I hA hB (heq.symm ▸ hH) hA
  rw [heq] at h₃
  have h₄ : 0 ≤ q I B H := mixedNef hx hp I _ (by simp [Fin.forall_fin_succ,hB,hH])
  have e : q I H H = q I A H + q I B H := by simpa [heq] using qLinear I hA.1 hB.1 hH.1 1
  have eq : Fin.cons H (fun _ : Fin n => H) = fun _ => H := by
    funext i; exact Fin.cases (by simp) (fun j => by simp) i
  rw [diag,← eq,← q,e]
  exact add_pos_of_pos_of_nonneg (h₂.trans_le h₃) h₄

theorem weightedIndexReal (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) (hh : AbsAmple H) (hd : RCartier D)
    (ho : q I D H = 0) (hq : I.pair H D D = 0) : FieldTrivial D := by
  exact weightedIndexCore hx hp I (posReal hx hp I hh) (fun C => realDirection hx hh hd
    (fun H => ∃ A, Framed (U := specBase k) X.toSpec (imagePoint C) H A)
    (fun _ => framed_multiple hx (specIso k) (overSpec X hp) (imagePoint C))) hd ho hq

end BCHM.NV.Increment.Fibre
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Complete
open Session1 Increment
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Y : Variety k} {π : X.S ⟶ U.S}

lemma ofTests (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    {H D : Divisor X} (hh : AbsAmple H) (hd : RCartier D)
    (h₁ : ∀ n (I : IntersectionForm X (n+1)), q I D H = 0)
    (h₂ : ∀ n (I : IntersectionForm X (n+2)), I.pair H D D = 0) : AbsTrivial D := by
  have h : FieldTrivial D := by
    have he := dimensionNat X
    generalize ((topologicalKrullDim X.S).unbotD 0).toNat = d at he
    cases d with
    | zero =>
      have := no_prime_of_dim_zero (X := X) (by simpa using he)
      have hz : D = 0 := Finsupp.ext fun P => isEmptyElim P
      rw [hz]
      exact ⟨realZero,fun C => ⟨0,cartierRes (restrict_zero C.f),by simp⟩⟩
    | succ n =>
      obtain ⟨I⟩ := formOfDim (n := n+1) hx hp he
      cases n with
      | zero =>
        apply Fibre.mixedDetect hx hp I hd
        intro A
        rw [Subsingleton.elim A (fun _ => H)]
        exact h₁ _ I
      | succ n => exact Fibre.weightedIndexReal hx hp I hh hd (h₁ _ I) (h₂ _ I)
  exact ⟨hd,fun C => zeroOnDegree hx C (h.2 C)⟩

lemma constantAmple (hp : IsHProjective X.toSpec) (u : U.S) (hu : ∀ x, π x = u)
    {H : Divisor X} (hh : Ample π H) : AbsAmple H := by
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top u)
  obtain ⟨r,c,A,ha,rfl⟩ := hh
  refine ⟨_,_,specIso k,overSpec X hp,r,c,A,fun j => ⟨(ha j).1,(ha j).2.1,?_⟩,rfl⟩
  intro O x hx
  have hv' (z : X.S) : π z ∈ V := by rw [hu];exact hv
  have ho (z : X.S) : X.toSpec z ∈ O.val := by
    rw [Subsingleton.elim (X.toSpec z) (X.toSpec x)]; exact hx
  obtain ⟨m,t,B,hm,hs,hb,hB,he⟩ := (ha j).2.2 ⟨V,hV⟩ x (hv' x)
  have eq : π ⁻¹ᵁ V = X.toSpec ⁻¹ᵁ O.val := by
    ext z; exact ⟨fun _ => ho z,fun _ => hv' z⟩
  refine ⟨m,t,B,hm,eq ▸ hs,hb,hB,fun z => ?_⟩
  exact (he z).trans (and_congr_left' (iff_of_true (hv' z) (ho z)))

lemma onNormalized (hx : IsNormal X.S) {D H : Divisor X} (hd : RCartier D)
    (ha : Ample π H) {u : U.S} (F : NormalizedFibre π u)
    {A B : Divisor F.F} (hA : Restricts (F.a.f ≫ F.i) H A)
    (hB : Restricts (F.a.f ≫ F.i) D B)
    (h₁ : ∀ n (I : IntersectionForm F.F (n+1)), q I B A = 0)
    (h₂ : ∀ n (I : IntersectionForm F.F (n+2)), I.pair A B B = 0) :
    TrivialAlong π D u := by
  let e := F.a.f ≫ F.i
  have := F.closed
  have := F.finite
  obtain ⟨G,hG,hg⟩ := Directed.ample_finite hx F.normal e ha
  have he := NR.normalizedFibreRange F
  have hg' : AbsAmple G := constantAmple (π := e ≫ π) F.proper u (fun x => he.le (Set.mem_range_self x)) hg
  have ht : AbsTrivial B := by
    refine ofTests F.normal F.proper hg' (realRes hB).2 (fun n I => ?_) (fun n I => ?_)
    · refine (trace_congr hx F.normal F.proper I (f := e) (A := Fin.cons D (fun _ => H))
        ?_ ?_).trans (h₁ n I)
      · simp [Fin.forall_fin_succ,hB,hG,e]
      simp [Fin.forall_fin_succ,hB,hA,e]
    refine (trace_congr hx F.normal F.proper I (f := e)
      (A := Fin.cons D (Fin.cons D (fun _ => H))) ?_ ?_).trans (h₂ n I)
    · simp [Fin.forall_fin_succ,hB,hG,e]
    simp [Fin.forall_fin_succ,hB,hA,e]
  have hk : e ≫ X.toSpec = F.F.toSpec := by
    unfold e
    rw [Category.assoc,F.overK,F.a.projective.2]
  exact fun C hC => NR.trivialOnImage hx F.normal F.proper hk hd hB ht C (he.symm ▸ hC)

end BCHM.NV.Complete
end
