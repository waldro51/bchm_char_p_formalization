module

public import BCHM.Session4.Lines
import BCHM.Session4.Nilpotent
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X : Variety k} {T : Scheme.{u}}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

private theorem equationPow {D : Divisor X} {V : X.S.Opens} {f : X.F}
    (hf : EquationOn D V f) (n : ℕ) : EquationOn (n • D) V (f^n) := by
  refine ⟨pow_ne_zero n hf.1, fun P hP => ?_⟩
  simp [ord, Scheme.ord_pow, Finsupp.smul_apply, nsmul_eq_mul, hf.2 P hP]

private theorem lineChart (P : Line X.S) (x : X.S) : ∃ i, x ∈ P.V i := by
  have h : x ∈ iSup P.V := by rw [P.cover]; trivial
  exact Opens.mem_iSup.mp h

/-- Two line bundle frames for multiples of the same divisor give the same
generation after taking the common multiple. -/
theorem generatesAcrossPresentations (hx : IsNormal X.S) {D : Divisor X}
    {P Q : Line X.S} {a b : ℕ} (hP : Presents P (a • D)) (hQ : Presents Q (b • D))
    {g : T ⟶ X.S} {n : ℕ} {O : T.Opens} (h : Generates P g n O) :
    Generates Q g (a*n) O := by
  obtain ⟨f,hf,hu⟩ := hP
  obtain ⟨e,he,hv⟩ := hQ
  have hpow (i : P.I) : EquationOn (a • (b • D)) (P.V i) ((f i)^b) := by
    rw [smul_comm a b D]
    exact equationPow (hf i) b
  choose q hq using fun (j : Q.I) (i : P.I) =>
    quotientUnit hx (equationPow (he j) a) (hpow i)
  let u (j : Q.I) (i : P.I) (y : X.S) (hj : y ∈ Q.V j) (hi : y ∈ P.V i) :=
    X.S.presheaf.germ (Q.V j ⊓ P.V i) y ⟨hj,hi⟩ (q j i).val
  have eqP (j : Q.I) (i l : P.I) (y : X.S) (hj : y ∈ Q.V j)
      (hi : y ∈ P.V i) (hl : y ∈ P.V l) :
      (X.S.presheaf.germ (P.V i ⊓ P.V l) y ⟨hi,hl⟩ (P.u i l).val)^b * u j i y hj hi =
        u j l y hj hl := by
    have : Nonempty (P.V i ⊓ P.V l : X.S.Opens) := ⟨⟨y,hi,hl⟩⟩
    have : Nonempty (Q.V j ⊓ P.V i : X.S.Opens) := ⟨⟨y,hj,hi⟩⟩
    have : Nonempty (Q.V j ⊓ P.V l : X.S.Opens) := ⟨⟨y,hj,hl⟩⟩
    apply IsFractionRing.injective (X.S.presheaf.stalk y) X.F
    simp only [u,map_mul,map_pow,Scheme.algebraMap_germ_eq_germToFunctionField,
      hq j i,hq j l,hu i l,div_pow]
    field_simp [(hf i).1,(hf l).1]
  have eqQ (j l : Q.I) (i : P.I) (y : X.S) (hj : y ∈ Q.V j)
      (hl : y ∈ Q.V l) (hi : y ∈ P.V i) :
      u j i y hj hi = (X.S.presheaf.germ (Q.V j ⊓ Q.V l) y ⟨hj,hl⟩ (Q.u j l).val)^a *
        u l i y hl hi := by
    have : Nonempty (Q.V j ⊓ Q.V l : X.S.Opens) := ⟨⟨y,hj,hl⟩⟩
    have : Nonempty (Q.V j ⊓ P.V i : X.S.Opens) := ⟨⟨y,hj,hi⟩⟩
    have : Nonempty (Q.V l ⊓ P.V i : X.S.Opens) := ⟨⟨y,hl,hi⟩⟩
    apply IsFractionRing.injective (X.S.presheaf.stalk y) X.F
    simp only [u,map_mul,map_pow,Scheme.algebraMap_germ_eq_germToFunctionField,
      hq j i,hq l i,hv j l,div_pow]
    field_simp [(he l).1,(hf i).1]
  intro x hxO
  obtain ⟨s,hs,i₀,hi₀,hgen⟩ := h x hxO
  let V (j : Q.I) := O ⊓ (g ⁻¹ᵁ Q.V j)
  let W (j : Q.I) (i : P.I) := V j ⊓ (g ⁻¹ᵁ P.V i)
  have hWA (j : Q.I) (i : P.I) : W j i ≤ O ⊓ (g ⁻¹ᵁ P.V i) :=
    fun _ hy => ⟨hy.1.1,hy.2⟩
  have hWQ (j : Q.I) (i : P.I) : W j i ≤ g ⁻¹ᵁ (Q.V j ⊓ P.V i) :=
    fun _ hy => ⟨hy.1.2,hy.2⟩
  let t (j : Q.I) (i : P.I) : Γ(T,W j i) :=
    (T.presheaf.map (homOfLE (hWA j i)).op (s i))^b *
      (T.presheaf.map (homOfLE (hWQ j i)).op (g.app _ (q j i).val))^n
  have germt (j : Q.I) (i : P.I) (y : T) (hy : y ∈ W j i) :
      T.presheaf.germ _ y hy (t j i) =
        (T.presheaf.germ (O ⊓ g ⁻¹ᵁ P.V i) y ⟨hy.1.1,hy.2⟩ (s i))^b *
          (g.stalkMap y (u j i (g y) hy.1.2 hy.2))^n := by
    simp only [t,map_mul,map_pow,TopCat.Presheaf.germ_res_apply]
    rw [← Scheme.Hom.germ_stalkMap_apply]
  have compatible (j : Q.I) : TopCat.Presheaf.IsCompatible T.presheaf (W j) (t j) := by
    intro i l
    apply TopCat.Presheaf.section_ext T.sheaf
    intro y hy
    change T.presheaf.germ (W j i ⊓ W j l) y hy
        (T.presheaf.map (Opens.infLELeft _ _).op (t j i)) =
      T.presheaf.germ (W j i ⊓ W j l) y hy
        (T.presheaf.map (Opens.infLERight _ _).op (t j l))
    erw [TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply,
      germt j i y hy.1,germt j l y hy.2]
    have hsection := hs i l y hy.1.1.1 hy.1.2 hy.2.2
    have htrans := congrArg (g.stalkMap y)
      (eqP j i l (g y) hy.1.1.2 hy.1.2 hy.2.2)
    rw [map_mul,map_pow] at htrans
    rw [hsection,← htrans]
    simp only [mul_pow,← pow_mul]
    rw [Nat.mul_comm b n]
    ring
  have glued (j : Q.I) : ∃ G : Γ(T,V j), ∀ i, ∀ y (hy : y ∈ W j i),
      T.presheaf.germ (V j) y hy.1 G = T.presheaf.germ (W j i) y hy (t j i) := by
    have hcover : V j ≤ iSup (W j) := by
      intro y hy
      obtain ⟨i,hi⟩ := lineChart P (g y)
      exact Opens.mem_iSup.mpr ⟨i,hy,hi⟩
    obtain ⟨G,hG,_⟩ := T.sheaf.existsUnique_gluing' (W j) (V j)
      (fun i => homOfLE inf_le_left) hcover (t j) (compatible j)
    refine ⟨G,fun i y hy => ?_⟩
    have hres : T.presheaf.map (homOfLE (inf_le_left : W j i ≤ V j)).op G = t j i :=
      hG i
    have hh := congrArg (T.presheaf.germ (W j i) y hy) hres
    rwa [TopCat.Presheaf.germ_res_apply] at hh
  choose G hG using glued
  refine ⟨G,?_,?_⟩
  · intro j l y hy hj hl
    obtain ⟨i,hi⟩ := lineChart P (g y)
    have hj' : y ∈ W j i := ⟨⟨hy,hj⟩,hi⟩
    have hl' : y ∈ W l i := ⟨⟨hy,hl⟩,hi⟩
    erw [hG j i y hj',hG l i y hl',germt j i y hj',germt l i y hl']
    have htrans := congrArg (g.stalkMap y) (eqQ j l i (g y) hj hl hi)
    rw [map_mul,map_pow] at htrans
    rw [htrans,mul_pow,← pow_mul]
    ring
  · obtain ⟨j,hj⟩ := lineChart Q (g x)
    refine ⟨j,⟨hxO,hj⟩,?_⟩
    have hj' : x ∈ W j i₀ := ⟨⟨hxO,hj⟩,hi₀.2⟩
    erw [hG j i₀ x hj',germt j i₀ x hj']
    have hqg : IsUnit (u j i₀ (g x) hj hi₀.2) :=
      (q j i₀).isUnit.map (X.S.presheaf.germ (Q.V j ⊓ P.V i₀) (g x) ⟨hj,hi₀.2⟩).hom
    exact (hgen.pow b).mul ((hqg.map (g.stalkMap x).hom).pow n)

/-- Pull back a generated power to a scheme whose image lies in the open of generation. -/
theorem Generates.pullTopOfRange {S B W : Scheme.{u}} {L : Line S} {g : B ⟶ S} {n : ℕ}
    {O : B.Opens} (h : Generates L g n O) (f : W ⟶ B) (hf : ∀ x : W, f x ∈ O) :
    Generates L (f ≫ g) n ⊤ := by
  intro x _
  obtain ⟨s,hs,i,hi,hu⟩ := h (f x) (hf x)
  have hle (j : L.I) : ⊤ ⊓ ((f ≫ g) ⁻¹ᵁ L.V j) ≤ f ⁻¹ᵁ (O ⊓ (g ⁻¹ᵁ L.V j)) :=
    fun y hy => ⟨hf y,hy.2⟩
  let t (j : L.I) : Γ(W,⊤ ⊓ ((f ≫ g) ⁻¹ᵁ L.V j)) :=
    W.presheaf.map (homOfLE (hle j)).op (f.app _ (s j))
  have heq (j : L.I) (y : W) (hy : (f ≫ g) y ∈ L.V j) :
      W.presheaf.germ (⊤ ⊓ ((f ≫ g) ⁻¹ᵁ L.V j)) y ⟨trivial,hy⟩ (t j) =
        f.stalkMap y (B.presheaf.germ (O ⊓ (g ⁻¹ᵁ L.V j)) (f y) ⟨hf y,hy⟩ (s j)) := by
    simp only [t,TopCat.Presheaf.germ_res_apply]
    exact (Scheme.Hom.germ_stalkMap_apply f _ y _ _).symm
  refine ⟨t,fun j l y hy hj hl => ?_,i,⟨trivial,hi.2⟩,?_⟩
  · rw [heq j y hj,heq l y hl,hs j l (f y) (hf y) hj hl,map_mul,map_pow]
    let a : S.presheaf.stalk (g (f y)) :=
      S.presheaf.germ (L.V j ⊓ L.V l) (g (f y)) ⟨hj,hl⟩ (L.u j l).val
    have e : (f ≫ g).stalkMap y a = f.stalkMap y (g.stalkMap (f y) a) :=
      congrArg (fun φ : S.presheaf.stalk (g (f y)) ⟶ W.presheaf.stalk y => φ a)
        (Scheme.Hom.stalkMap_comp f g y)
    exact congrArg (fun z : W.presheaf.stalk y => z^n *
      f.stalkMap y (B.presheaf.germ (O ⊓ (g ⁻¹ᵁ L.V l)) (f y) ⟨hf y,hl⟩ (s l))) e.symm
  · rw [heq i x hi.2]
    exact hu.map (f.stalkMap x).hom

theorem fibreGenerationProof {U : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}
    [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hπ : ProjectiveOver π) (u : U.S) (hu : IsClosed ({u} : Set U.S))
    (F : Set X.S) (hF : π ⁻¹' {u} ⊆ F) (hs : SemiOn π L F)
    (P : Line X.S) (m : ℕ) (hm : 0 < m) (hP : Presents P (m • L)) :
    Fibrewise π P u := by
  obtain ⟨r,Q,R,i,hr,hQ,hi,_,hR,n,hn,hgen⟩ := hs
  let A := π.fiber u
  let b := π.fiberToSpecResidueField u
  let g := π.fiberι u
  let I := Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds A)
  let j := I.subschemeι
  let v := j ≫ g
  have hj : Function.Surjective j := by
    have hU : Set.range j = Set.univ := by
      rw [Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    exact Set.range_eq_univ.mp hU
  have hπv (x : I.subscheme) : π (v x) = u := by
    have hh : g (j x) ∈ Set.range g := Set.mem_range_self _
    rwa [π.range_fiberι u] at hh
  have hFv (x : I.subscheme) : v x ∈ F := hF (hπv x)
  have hk : i.ker ≤ v.ker := by
    have hsup : (i.ker.comap v).support = ⊤ := by
      rw [← top_le_iff]
      intro x _
      rw [Scheme.IdealSheafData.support_comap]
      exact i.range_subset_ker_support (hR.symm ▸ hFv x)
    have hbot : i.ker.comap v = ⊥ :=
      Scheme.IdealSheafData.support_eq_top_iff.mp hsup
    rw [← Scheme.IdealSheafData.map_bot v,Scheme.IdealSheafData.le_map_iff_comap_le,hbot]
  let f := IsClosedImmersion.lift i v hk
  have hf : f ≫ i = v := IsClosedImmersion.lift_fac i v hk
  obtain ⟨V,hV,huV,_⟩ := exists_isAffineOpen_mem_and_subset
    (show u ∈ (⊤ : U.S.Opens) from trivial)
  have hQgen : Generates Q v n ⊤ := by
    rw [← hf]
    exact (hgen ⟨V,hV⟩).pullTopOfRange f fun x => by
      change π ((f ≫ i) x) ∈ V
      rw [hf,hπv]
      exact huV
  have hPgen : Generates P (j ≫ g) (r*n) ⊤ :=
    generatesAcrossPresentations hx hQ hP hQgen
  have hproj : IsProjectiveMorphism b :=
    IsProjectiveMorphism.baseChange hπ.1 (U.S.fromSpecResidueField u)
  have : IsProper b := isProper_of_isProjectiveMorphism _ hproj
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace b
  let a := b ≫ U.S.fromSpecResidueField u ≫ U.toSpec
  have : Fact p.Prime := ⟨hp⟩
  have hc : Stacks.Frobenius.IsInCharacteristic A p := by
    simpa only [map_natCast,map_zero] using congrArg
      ((Scheme.ΓSpecIso (.of k)).inv ≫ a.appTop) (CharP.cast_eq_zero k p)
  obtain ⟨e,he⟩ := thickeningPullPower hc j hj g P (r*n) hPgen
  exact ⟨p^e*(r*n),Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos hr hn),he⟩

end BCHM.BPF
end
