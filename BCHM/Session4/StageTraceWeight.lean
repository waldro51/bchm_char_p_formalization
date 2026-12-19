module

public import BCHM.Session4.StageQRestriction
public import BCHM.Session4.StageNefPull
public import BCHM.Session4.PointDegrees
public import BCHM.Session4.StageOneComponent
public import BCHM.Session4.FacePull
import BCHM.Session4.DirCuts
import BCHM.Session4.StageRestrict
import BCHM.Session4.ConnectedFinite
import BCHM.Session4.StageLineCompare
import BCHM.Session4.ExPullback
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
    {π : X.S ⟶ U.S} {f : Y.S ⟶ X.S} {D : Divisor X} {G : Divisor Y}

theorem SemiOn.divide {A : Set X.S} {n : ℕ} (hn : 0 < n)
    (h : SemiOn π (n • D) A) : SemiOn π D A := by
  obtain ⟨r,L,T,i,hr,hL,hi,hT,hs,hgen⟩ := h
  exact ⟨r*n,L,T,i,mul_pos hr hn,by rwa [mul_smul],hi,hT,hs,hgen⟩

/-- The domain of a genuine Cartier restriction need not dominate its
target, and the closed subset being tested can be any reduced subscheme. -/
theorem SemiOn.pullQ {A : Set X.S} {B : Set Y.S} (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hg : QPull f G D) (hc : IsClosed B) (hle : B ⊆ f ⁻¹' A)
    (hs : SemiOn π D A) : SemiOn (f ≫ π) G B := by
  obtain ⟨m,hm,hD⟩ := hg.exact
  obtain ⟨L,hL⟩ := lineOfCartier hx hD.1
  obtain ⟨r,H,R,u,hr,hH,hu,_,hu',n,hn,hgen⟩ := hs
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨B,hc⟩ : Closeds Y.S)
  let i := J.subschemeι
  have he : Set.range i = B := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have hsub : Set.range (i ≫ f) ⊆ Set.range u := by
    rw [hu']
    rintro _ ⟨x,rfl⟩
    exact hle (he ▸ (Set.mem_range_self x : i x ∈ Set.range i))
  obtain ⟨a,ha⟩ := liftReduced u _ hsub
  refine ⟨m,L.pull f,J.subscheme,i,hm,hL.restrict hx hD,inferInstance,inferInstance,he,
    r*n,mul_pos hr hn,fun O => ?_⟩
  have hh := (hgen O).pullOpen a
  rw [← Scheme.Hom.comp_preimage,← Category.assoc,ha,Category.assoc] at hh
  rw [generatesPull]
  exact generatesAcrossPresentations hx hH hL hh

theorem traceRemainder {P : Prime X} {N : PrimeNormalization P}
    (hx : IsNormal X.S) (hD : QCartier D) (he : 0 ≤ D) (hP : D P = 0) :
    ∃ F : Divisor N.T, QPull N.ν F D ∧ 0 ≤ F ∧ support F = N.ν ⁻¹' support D := by
  obtain ⟨m,hm,hD⟩ := hD
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hη : N.ν (genericPoint N.T.S) ∉ support (m • D) := by
    rw [supportNsmul hm,N.data.2.1,← Directed.support_prime_iff]
    exact Finsupp.notMem_support_iff.mpr hP
  obtain ⟨F,hF,hF₀,hFs⟩ := restrictEffectiveCartier N.normal hx hD (nsmul_nonneg he m) hη
  have heq : m • ((m:ℝ)⁻¹ • F) = F := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hm'.ne']
  refine ⟨(m:ℝ)⁻¹ • F,QPull.ofExact hm (by rwa [heq]),smul_nonneg (inv_pos.mpr hm').le hF₀,?_⟩
  rw [← supportNsmul hm,heq,hFs,supportNsmul hm]

private theorem rationalIndex (b : ℚ) (hb : 0 < b) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m : ℝ) * b = n := by
  have hden : (0 : ℝ) < b.den := Nat.cast_pos.mpr b.den_pos
  have he : (b.den : ℝ) * (b:ℝ) = b.num := by
    rw [Rat.cast_def]
    field_simp
  have hn : 0 < (b.num : ℝ) := he ▸ mul_pos hden (by exact_mod_cast hb : (0 : ℝ) < b)
  exact ⟨b.den,b.num.toNat,b.den_pos,(by
    have hz : 0 < b.num := by exact_mod_cast hn
    omega),
    he.trans (by exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast hn.le : 0 ≤ b.num)).symm)⟩

theorem traceWeight (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hπ : ProjectiveOver π) (hf : ProjectiveOver f) (b : ℚ) (hb : 0 < b)
    (hD : QCartier D) (hn : Nef π D) {A : Set X.S} (hc : IsClosed A) (hs : SemiOn π D A) :
    ∃ (M : Divisor Y) (m n : ℕ), 0 < m ∧ 0 < n ∧ RestrictsCartier f (n • D) (m • M) ∧
      QPull f M ((b:ℝ) • D) ∧ Nef (f ≫ π) M ∧ SemiOn (f ≫ π) M (f ⁻¹' A) := by
  obtain ⟨a,ha,hD⟩ := hD
  obtain ⟨u,v,hu,hv,huv⟩ := rationalIndex b hb
  let m := a*u
  let n := a*v
  have hm : 0 < m := mul_pos ha hu
  have hn' : 0 < n := mul_pos ha hv
  have hmult : m • ((b:ℝ) • D) = n • D := by
    rw [mul_smul a u,← Nat.cast_smul_eq_nsmul ℝ u,smul_smul,huv,
      Nat.cast_smul_eq_nsmul,mul_smul a v]
  have hq : Cartier (n • D) := by
    unfold n
    rw [mul_comm a v,mul_smul]
    exact (restrict_nat (Classical.choose_spec (restrictCartier_exists hx (𝟙 X.S) hD)) v).1
  obtain ⟨V,hV⟩ := restrictCartier_exists hx f hq
  let M := (m:ℝ)⁻¹ • V
  have hM : m • M = V := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]
  have hp : QPull f M ((b:ℝ) • D) := QPull.ofExact hm (by rwa [hmult,hM])
  have hs' : SemiOn π ((b:ℝ) • D) A :=
    SemiOn.divide hm (by rw [hmult]; exact hs.multiple hx n)
  refine ⟨M,m,n,hm,hn',by rwa [hM],hp,?_,
    SemiOn.pullQ hx hy hp (hc.preimage f.continuous) le_rfl hs'⟩
  have hproj : ProjectiveOver (f ≫ π) :=
    ⟨IsProjectiveMorphism.comp hf.1 hπ.1,by rw [Category.assoc,hπ.2,hf.2]⟩
  apply nefOfActualRestriction hf.2 hx hy hπ hproj _ hp.asReal
  apply (nefCurveCriterion _ hπ hx _ (realSmul hn.1 _)).mpr
  intro C hC
  rw [degree_smul hx C hn.1]
  exact mul_nonneg (by exact_mod_cast hb.le) ((nefCurveCriterion π hπ hx _ hn.1).mp hn C hC)

theorem Stein.multiple {Z : Variety k} {g : X.S ⟶ Z.S} {m : ℕ}
    (h : Stein π D g) (hm : 0 < m) : Stein π (m • D) g := by
  obtain ⟨hc,q,P,hq,he,⟨r,hr,hP⟩,ha,hg⟩ := h
  refine ⟨hc,q,m • P,hq,he,⟨r,hr,?_⟩,?_,hg.multiple m⟩
  · rw [smul_comm]
    exact (restrict_nat (Classical.choose_spec (restrictCartier_exists hc.2.1 (𝟙 Z.S) hP)) m).1
  · rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact ampleScale ha (Nat.cast_pos.mpr hm)

end BCHM.BPF
end
