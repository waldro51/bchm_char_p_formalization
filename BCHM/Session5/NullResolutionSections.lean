module

public import BCHM.Session5.NullResolutionDegrees
public import BCHM.Session5.MovCut
import BCHM.Session5.MovNefTop
import BCHM.Session5.MovJet
import BCHM.Session5.MovAsymptotic
import BCHM.Session5.MovCovers
import BCHM.Session5.DesMixed
import BCHM.Session5.DesRestriction
import BCHM.Session1.Linear
import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a model over the normalized fibre a lower bound for mixed
degree gives a lower bound for sections. Both terms of the sum
come from ample classes. Choose representatives given by positive
sums of nef Cartier classes before approximating their coefficients. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.NullResolution
open Session1
variable {k : Type u} [Field k] {X T F U : Variety k}
variable {π : X.S ⟶ U.S} {n : ℕ}

lemma addSystems {D E : Divisor T} (hd : MovingJet.System D) (he : MovingJet.System E) :
    MovingJet.System (D + E) := by
  obtain ⟨m,c,A,hA,rfl⟩ := hd
  obtain ⟨n,d,B,hB,rfl⟩ := he
  refine ⟨m+n,Fin.append c d,Fin.append A B,?_,by simp [Fin.sum_univ_add]⟩
  intro i
  cases i using Fin.addCases <;> simp [hA,hB]

lemma manySections {v : Divisor T → ℝ} (hv : IsVolume T n v)
    {M : Divisor T} (hm : RCartier M) {l : ℕ} (hc : Cartier (l • M))
    (hl : 0 < l) {r : ℕ} {δ : ℝ} (hb : (r : ℝ) * δ / 2 < v M) :
    ∀ᶠ m : ℕ in atTop, ((m : ℝ) * l)^n * r * δ ≤
      2 * (n.factorial : ℝ) * hZero ((m*l) • M) := by
  have hs : (l : ℝ)^n * (r * δ / 2) < v (l • M) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,hv.2.1 _ hm _ (Nat.cast_nonneg _)]
    exact mul_lt_mul_of_pos_left hb (by positivity)
  filter_upwards [(hv.1 _ hc).eventually (lt_mem_nhds hs),eventually_gt_atTop 0] with m ht hm0
  have he := (lt_div_iff₀ (show 0 < (m : ℝ)^n by positivity)).mp ht
  rw [mul_smul,mul_pow]
  linarith

variable [IsAlgClosed k]

lemma lowerVolume (ht : IsNormal T.S) (pt : IsHProjective T.toSpec)
    {L A E : Divisor T} (hl : AbsNef L) (ha : AbsNef A) (he : AbsNef E)
    (I : IntersectionForm T (n+1)) {δ : ℝ} (hδ : 0 < δ)
    (hd : δ ≤ I.value (Fin.cons L (fun _ => A))) (r : ℕ) (hr : 0 < r)
    (h : ∀ C : Curve T, degree C (A + r • L) = degree C E)
    {v : Divisor T → ℝ} (hv : IsVolume T (n+1) v) : (r : ℝ) * δ / 2 < v E := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hm : AbsNef ((r : ℝ) • L) := by
    refine ⟨realSmul hl.1 _,fun C => ?_⟩
    rw [degree_smul ht C hl.1]
    exact mul_nonneg hr'.le (hl.2 C)
  have hb := MovingTop.mixedLower ht pt I (δ := 1) one_pos hm he ha
    (F := 0) le_rfl realZero fun C => by
      rw [degree_zero ht C,add_zero,one_smul,add_comm,Nat.cast_smul_eq_nsmul,h]
  rw [one_pow,one_mul] at hb
  change Increment.q I ((r : ℝ) • L) A ≤ _ at hb
  have hz : Increment.q I 0 A = 0 := by
    simpa using (Increment.qLinear I realZero realZero ha.1 1).symm
  have hs := Increment.qLinear I realZero hl.1 ha.1 (r : ℝ)
  rw [zero_add,hz,zero_add] at hs
  rw [hs] at hb
  obtain ⟨H,hH⟩ := MovingTop.ampleWitness ht pt
  rw [MovingTop.nefTop ht I hv he hH]
  exact (half_lt_self (mul_pos hr' hδ)).trans_le
    ((mul_le_mul_of_nonneg_left hd hr'.le).trans hb)

theorem sections (hπ : ProjectiveOver π) (P : Polarized π) {q : F.S ⟶ X.S}
    (hq : q ≫ X.toSpec = F.toSpec) (hv : ∀ x y, π (q x) = π (q y))
    (a : Modification T F) (u : T.S ⟶ P.W.S) (hf : IsNormal F.S)
    (ht : IsNormal T.S) (pt : IsHProjective T.toSpec) (hu : u ≫ P.a.f = a.f ≫ q)
    {L : Divisor T} (hL : Restricts (u ≫ P.b) P.L L)
    {H : Divisor F} (hh : AbsAmple H) {A : Divisor T} (hA : PullsTo a H A)
    (I : IntersectionForm T (n+1)) {δ : ℝ} (hδ : 0 < δ)
    (hd : δ ≤ I.value (Fin.cons L (fun _ => A))) (r : ℕ) (hr : 0 < r) :
    ∃ (M : Divisor T) (l : ℕ), RCartier M ∧ 0 < l ∧ Cartier (l • M) ∧
      (∀ C : Curve T, degree C M ≤ degree C (A + r • L)) ∧
      ∀ᶠ m : ℕ in atTop, ((m : ℝ) * l)^(n+1) * r * δ ≤
        2 * ((n+1).factorial : ℝ) * hZero ((m*l) • M) := by
  have he : (u ≫ P.b) ≫ P.ρ = a.f ≫ q ≫ π := by
    rw [Category.assoc,P.compatible,← Category.assoc,hu,Category.assoc]
  have hk : (u ≫ P.b) ≫ P.Y.toSpec = T.toSpec := by
    rw [← P.projective.2,← Category.assoc,he,Category.assoc,Category.assoc,hπ.2,hq,a.projective.2]
  have hg (x y : T.S) : P.ρ ((u ≫ P.b) x) = P.ρ ((u ≫ P.b) y) := by
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,he]
    exact hv _ _
  have hl := nef hπ P hq hv a u ht hu hL
  have hH := Increment.absReal hh
  obtain ⟨B,hB,hc,_⟩ := pullbackExists hf ht a H hH
  have ha := pullNef hf ht a hh hA ((equalPulls hf ht hH hB hA) ▸ hc)
  obtain ⟨V,g,i,-,ham⟩ := hh
  have : Subsingleton V.S := V.toSpec.homeomorph.injective.subsingleton
  obtain ⟨D,hD,sd,nd⟩ := MovingJet.systemPull ht hf a.projective.2
    (fun _ _ => Subsingleton.elim _ _) ham
  obtain ⟨G,hG,sg,ng⟩ := MovingJet.systemPull ht P.normalY hk hg P.ample
  let E := D + (r : ℝ) • G
  have hn : AbsNef E := by
    refine ⟨realAdd nd.1 (realSmul ng.1 _),fun C => ?_⟩
    rw [show E = D + (r : ℝ) • G from rfl,linearDegree ht C _ _ _ nd.1 ng.1]
    exact add_nonneg (nd.2 C) (mul_nonneg (Nat.cast_nonneg _) (ng.2 C))
  have h (C : Curve T) : degree C (A + r • L) = degree C E := by
    have hd' : degree C A = degree C D := (mapDegPull ht ht hf C C.overK hH hA).trans
      (mapDegRestriction ht ht hf C C.overK a.projective.2 hD).symm
    have hg' : degree C L = degree C G := (mapDegRestriction ht ht P.normalY C C.overK hk hL).trans
      (mapDegRestriction ht ht P.normalY C C.overK hk hG).symm
    unfold E
    rw [← Nat.cast_smul_eq_nsmul ℝ,linearDegree ht C _ _ _ ha.1 hl.1,
      linearDegree ht C _ _ _ nd.1 ng.1,hd',hg']
  have hs : MovingJet.System E := addSystems sd (sg.scale (by exact_mod_cast hr))
  have hvol := Growth.volumeSpec (Nat.succ_pos _) ht pt I.dimension
  have hb := lowerVolume ht pt hl ha hn I hδ hd r hr h hvol
  obtain ⟨M,l,hm,hl,hc,hb',hdeg⟩ := MovingJet.rationalBelow ht hvol hs hb
  exact ⟨M,l,hm,hl,hc,fun C => (hdeg C).trans_eq (h C).symm,
    manySections hvol hm hc hl hb'⟩

end BCHM.NV.NullResolution
end
